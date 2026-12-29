import Lean.Replay
import Lean.Util.FoldConsts

/-!
Replay in dependency order, keeping the imported regions alive throughout.
The destination initially contains only external dependencies. Every local
declaration is taken from the private module data, including proof bodies.
Repeated generated theorem names receive a separate check of each proof
under a fresh name in a temporary kernel environment. No such alias is
retained in the environment used to check other declarations.
Trace the axioms in the transitive dependency graph directly from types and
values, independently of the stored `#print axioms` summaries.
Run with `lake env lean -j2 -M 8192 --run NonAffineSinkhorn/Replay.lean`.
-/
open Lean

def checkDependencies (env : Kernel.Environment) (roots : List Name) : IO Unit := do
  let mut todo := roots
  let mut seen : Std.HashSet Name := {}
  let mut used : NameSet := {}
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | throw <| IO.userError s!"Unknown dependency: {n}"
    if ci.isAxiom then
      unless #[`propext, `Classical.choice, `Quot.sound].contains n do
        throw <| IO.userError s!"Unexpected axiom: {n}"
      used := used.insert n
    for k in ci.getUsedConstantsAsSet do
      if !seen.contains k then todo := k :: todo
  IO.println s!"Traced {seen.size} constants including external dependencies; axioms: {used.toArray.qsort Name.lt}"

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let root := `Formalization.NonAffineSinkhorn
  let project := fun (n : Name) => (`Formalization).isPrefixOf n
  -- Read project files only once, like leanchecker's per-file mode. Loading
  -- Mathlib twice in one process can exhaust the Windows address mappings.
  let mut pending := [(root, false)]
  let mut loaded : Std.HashMap Name ModuleData := {}
  let mut order := #[]
  let mut finished : NameSet := {}
  let mut deps : NameSet := {}
  while !pending.isEmpty do
    let (m, close) := pending.head!
    pending := pending.tail!
    if finished.contains m then continue
    if close then
      order := order.push m
      finished := finished.insert m
      continue
    if loaded.contains m then throw <| IO.userError s!"Import cycle through {m}"
    let obj ← findOLean m
    let srv := OLeanLevel.server.adjustFileName obj
    let priv := OLeanLevel.private.adjustFileName obj
    let paths := if ← srv.pathExists then #[obj, srv, priv] else #[obj]
    let parts ← readModuleDataParts paths
    let some (pub, _) := parts[0]? | throw <| IO.userError s!"No public data: {m}"
    let some (d, _) := parts.back? | throw <| IO.userError s!"No module data: {m}"
    if pub.isModule && parts.size != 3 then throw <| IO.userError s!"No private data: {m}"
    loaded := loaded.insert m d
    pending := (m, true) :: pending
    for imp in pub.imports do
      if project imp.module then
        pending := (imp.module, false) :: pending
      else deps := deps.insert imp.module
  IO.println s!"Loaded private data for {order.size} project modules"
  (← IO.getStdout).flush
  let base ← importModules (deps.toArray.map fun n => { module := n }) {} 0
  unless base.header.trustLevel == 0 && !(base.header.moduleNames.any project) do
    throw <| IO.userError "Expected an external-only base with trust level zero"
  IO.println s!"Base: {base.header.moduleNames.size} external modules, no project imports"
  let mut dst := base.toKernelEnv
  let mut files := 0
  let mut records := 0
  let mut proofs := 0
  let mut duplicates := 0
  let mut roots := []
  for m in order do
    let d := loaded[m]!
    unless d.constNames == d.constants.map (·.name) do
      throw <| IO.userError s!"Inconsistent constant list: {m}"
    let mut batch : Std.HashMap Name ConstantInfo := {}
    let mut repeats := #[]
    for ci in d.constants do
      if ci.isUnsafe || ci.isPartial || ci.isAxiom then
        throw <| IO.userError s!"Refusing {m}: {ci.name}"
      if batch.contains ci.name then
        throw <| IO.userError s!"Repeated name in {m}: {ci.name}"
      if let some prev := dst.find? ci.name then
        let .thmInfo t := ci | throw <| IO.userError s!"Duplicate non-theorem: {ci.name}"
        let .thmInfo old := prev | throw <| IO.userError s!"Name collision: {ci.name}"
        unless old.type == t.type && old.levelParams == t.levelParams && old.all == t.all do
          throw <| IO.userError s!"Conflicting declarations: {ci.name}"
        repeats := repeats.push t
      batch := batch.insert ci.name ci
      roots := ci.name :: roots
      if ci.isTheorem then proofs := proofs + 1
    dst ← dst.replay batch
    for t in repeats do
      let fresh := `RecheckDuplicate ++ t.name
      if (dst.find? fresh).isSome then throw <| IO.userError s!"Name in use: {fresh}"
      let dup := ConstantInfo.thmInfo { t with name := fresh, all := [fresh] }
      let temp ← dst.replay (({} : Std.HashMap Name ConstantInfo).insert fresh dup)
      unless (temp.find? fresh).any (·.isTheorem) do
        throw <| IO.userError s!"Missing additional check: {t.name}"
      for n in dup.getUsedConstantsAsSet do roots := n :: roots
      IO.println s!"Rechecked duplicate {t.name} from {m}"
      duplicates := duplicates + 1
    for ci in d.constants do
      let some info := dst.find? ci.name
        | throw <| IO.userError s!"Missing {ci.name} after replay"
      unless info.type == ci.type && info.levelParams == ci.levelParams do
        throw <| IO.userError s!"Type mismatch: {ci.name}"
    records := records + batch.size
    files := files + 1
    IO.println s!"OK {m}: {batch.size}"
    (← IO.getStdout).flush
  unless files > 0 && files == loaded.size && proofs > 0 do
    throw <| IO.userError "Incomplete replay"
  for n in #[`NonAffineSinkhorn.nonaffine_expansion, `NonAffineSinkhorn.Radial.lipschitz_obstruction,
      `NonAffineSinkhorn.lipschitz_cluster_interval, `NonAffineSinkhorn.Grid.criterion,
      `NonAffineSinkhorn.Grid.cauchy_iff, `NonAffineSinkhorn.Grid.cluster,
      `NonAffineSinkhorn.Grid.geometric_limit, `NonAffineSinkhorn.Radial.wave_finite_sums] do
    unless (dst.find? n).any (·.isTheorem) do throw <| IO.userError s!"Missing result: {n}"
  checkDependencies dst roots
  IO.println s!"Kernel replay passed: {files} modules, {records} records, {proofs} theorem records, {duplicates} duplicate theorem proofs rechecked."
