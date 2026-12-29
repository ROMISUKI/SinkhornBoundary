import Formalization
import Lean.Util.CollectAxioms

/-!
Run from the project root. First match the source tree against the
modules actually loaded by Lean. Inspect every declaration in those
modules, including private helpers. Individual paper audits print the
types and dependencies of the principal results.
-/
open Lean Elab Command

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let files ← (System.FilePath.mk "Formalization").walkDir
  let mut sources := ({} : NameSet).insert `Formalization
  for file in files do
    unless file.extension == some "lean" do continue
    let mod : Name := (file.withExtension "").components.foldl .str .anonymous
    sources := sources.insert mod
  let roots := #[`Formalization.NonAffineSinkhorn, `Formalization.SinkhornBoundary]
  for mod in env.header.moduleNames do
    unless (`Formalization).isPrefixOf mod do continue
    unless sources.contains mod do throwError "Imported module has no source: {mod}"
    sources := sources.erase mod
  unless sources.isEmpty do throwError "Unreachable modules: {sources.toList}"
  let mut stats : Std.HashMap Name (Nat × Nat × Nat) := {}
  let mut used : NameSet := {}
  let mut decls : Nat := 0
  let mut thms : Nat := 0
  let mut modules : Nat := 0
  for i in *...env.header.moduleNames.size do
    let mod := env.header.moduleNames[i]!
    unless (`Formalization).isPrefixOf mod do continue
    modules := modules + 1
    let root := (roots.find? (·.isPrefixOf mod)).getD `Formalization
    let (m, d, t) := stats.getD root (0, 0, 0)
    let mut numThms := 0
    for name in env.header.moduleData[i]!.constNames do
      decls := decls + 1
      let some info := env.find? name
        | throwError "{mod}: cannot inspect declaration {name}"
      if let .thmInfo _ := info then numThms := numThms + 1
      let deps ← liftCoreM <| collectAxioms name
      for dep in deps do
        unless allowed.contains dep do
          throwError "{mod}: {name} depends on {dep}"
        used := used.insert dep
    thms := thms + numThms
    stats := stats.insert root (m + 1, d + env.header.moduleData[i]!.constNames.size, t + numThms)
  for root in roots do
    let (m, d, t) := stats.getD root (0, 0, 0)
    if t == 0 then throwError "No theorems in {root}"
    logInfo m!"{root}: {m} modules, {d} declarations, {t} theorem declarations."
  if decls == 0 then throwError "No project declarations found"
  logInfo m!"Axioms used: {used.toArray.qsort Name.lt}"
  logInfo m!"Axiom audit passed for {decls} declarations in {modules} project modules ({thms} theorem declarations including generated helpers)."
