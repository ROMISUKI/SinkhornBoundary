"""Reproduce the declaration list or verify the saved Lean 4.36 audit.

Run in the project root after building Formalization.NonAffineSinkhorn.
`--generate` writes the library audit. The consumer examples have their
own declarations and paired commands. `--run` executes both files in Lean
and saves their outputs as UTF-8. With no options, check saved files only.
"""

import argparse
from collections import Counter
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "Formalization" / "NonAffineSinkhorn"
AUDIT = ROOT / "Audit" / "NonAffineSinkhorn.lean"
LOG = ROOT / "NonAffineSinkhorn" / "Audit.log"
DIRECT = AUDIT.with_name("NonAffineSinkhornDirect.lean")
DIRECT_LOG = LOG.with_name("Direct.log")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
DECL = re.compile(r"^(?:@\[simp\] )?(theorem|lemma|def|abbrev|structure) (\S+)")
IMPORT = re.compile(r"^public import Formalization\.NonAffineSinkhorn\.(\w+)$", re.M)
FORBIDDEN = re.compile(
    r"\b(?:sorry|admit|sorryAx|axiom|axioms|native_decide|unsafe|implemented_by|extern|opaque|partial)\b"
    r"|debug\.skipKernelTC"
)


def check(ok, msg):
    if not ok:
        raise SystemExit(msg)


def declarations(path, text):
    """The modules use named namespaces, plus a few sections."""
    stack = []
    for ln, line in enumerate(text.splitlines(), 1):
        at = f"{path.name}:{ln}"
        if line.startswith("namespace "):
            stack.append((line.split()[1], True))
        elif line == "section" or line.startswith("section "):
            stack.append((line[7:].strip(), False))
        elif line == "end" or line.startswith("end "):
            check(stack and stack.pop()[0] == line[3:].strip(), f"{at}: scope mismatch")
        elif m := DECL.match(line):
            prefix = [name for name, is_namespace in stack if is_namespace]
            yield m[1], ".".join(prefix + [m[2]])
        elif re.search(r"\b(?:theorem|lemma|def|abbrev|structure)\s+\S+", line):
            check(not line.startswith(("@", "private ", "protected ", "noncomputable ", " ")),
                  f"{at}: inspect declaration syntax: {line}")
    check(not stack, f"{path.name}: unclosed scope")


def inventory():
    sources = {p.stem: p.read_text("utf-8") for p in sorted(SRC.glob("*.lean"))}
    root = SRC.with_suffix(".lean").read_text("utf-8")
    pending, seen = IMPORT.findall(root), set()
    while pending:
        mod = pending.pop()
        if mod not in seen:
            seen.add(mod)
            pending.extend(IMPORT.findall(sources[mod]))
    check(seen == sources.keys(), f"Unimported modules: {sources.keys() - seen}")
    check(not FORBIDDEN.search(root), "Inspect umbrella module")
    lines = ["import Formalization.NonAffineSinkhorn", "", "open NonAffineSinkhorn"]
    names, counts = [], Counter()
    for mod, text in sources.items():
        check(not FORBIDDEN.search(text), f"Inspect {mod}.lean")
        lines.extend(["", f"-- {mod}.lean"])
        for kind, name in declarations(SRC / f"{mod}.lean", text):
            lines.extend([f"#check {name}", f"#print axioms {name}"])
            counts[kind] += 1
            names.append(name)
    check(len(set(names)) == len(names), "Repeated declaration name")
    print(f"{len(seen)} modules; {len(names)} pairs: {dict(counts)}")
    return "\n".join(lines) + "\n", names


def direct_inventory():
    body, sep, commands = DIRECT.read_text("utf-8").partition("#check ")
    check(sep and not FORBIDDEN.search(body), f"Inspect {DIRECT.name}")
    names = [name for _, name in declarations(DIRECT, body)]
    check(names and len(names) == len(set(names)), "Missing or repeated direct check")
    expected = "".join(f"#check {name}\n#print axioms {name}\n" for name in names)
    check(sep + commands == expected, "Direct checks do not match the declarations")
    print(f"Direct checks: {len(names)} pairs")
    return names


def verify_log(names, text):
    check(not re.search(r"\b(?:error|warning):", text), "Lean diagnostics in audit log")
    checked, used = [], set()
    for line in text.splitlines():
        m = re.fullmatch(r"'(.+)' (?:depends on axioms: \[(.*)\]|does not depend on any axioms)", line)
        if m:
            checked.append(m[1])
            if m[2]:
                used.update(k.strip() for k in m[2].split(","))
    check(checked == names, f"Audit output differs: {len(checked)} results. "
                            f"Missing: {sorted(set(names) - set(checked))[:8]}")
    check(used <= ALLOWED, f"Unexpected axioms: {used - ALLOWED}")
    print(f"Verified {len(checked)} axiom reports; union: {sorted(used)}")


def check_file(path, log, names, run):
    if run:
        command = ["lake", "env", "lean", "-j2", path.relative_to(ROOT).as_posix()]
        print(" ".join(command), flush=True)
        result = subprocess.run(command, cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if result.returncode:
            raise SystemExit(result.stdout.decode("utf-8", errors="replace")[-4000:])
        verify_log(names, result.stdout.decode("utf-8-sig"))
        log.write_bytes(result.stdout)
    else:
        verify_log(names, log.read_text(encoding="utf-8-sig"))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--generate", action="store_true")
    parser.add_argument("--run", action="store_true")
    args = parser.parse_args()
    expected, names = inventory()
    direct = direct_inventory()
    if args.generate:
        old = set(re.findall(r"^#check (\S+)", AUDIT.read_text("utf-8"), re.M)) if AUDIT.exists() else set()
        check(old <= set(names), f"Existing checks would be lost: {old - set(names)}")
        AUDIT.write_bytes(expected.encode("utf-8"))
    check(AUDIT.read_text("utf-8") == expected, "Audit is out of date; run with --generate")
    if args.run or not args.generate:
        check_file(AUDIT, LOG, names, args.run)
        check_file(DIRECT, DIRECT_LOG, direct, args.run)


if __name__ == "__main__":
    main()
