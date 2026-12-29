"""Rebuild the project, check the entire import tree, then run the paper audits."""

import argparse
from pathlib import Path
import re
import subprocess
import sys


ROOT = Path(__file__).resolve().parents[1]
AUDIT = ROOT / "Audit"
PAPERS = ("NonAffineSinkhorn",)
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
AXIOM_REPORT = re.compile(
    r"^'([^\n]+?)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
    re.M,
)


def source_check():
    """Also check for unused placeholders and changes to kernel checking options."""
    banned = re.compile(
        r"\b(?:sorry|sorryAx|admit|native_decide)\b|^\s*(?:(?:public|private)\s+)?axioms?\b"
        r"|set_option\s+debug\.skipKernelTC\s+true"
    )
    files = [ROOT / "Formalization.lean", *(ROOT / "Formalization").rglob("*.lean")]
    for path in files:
        for i, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
            if banned.search(line):
                raise SystemExit(f"{path.relative_to(ROOT)}:{i}: check source: {line.strip()}")
    print(f"Source scan passed for {len(files)} Lean modules.", flush=True)


def run(*args):
    print(">", *args, flush=True)
    proc = subprocess.run(args, cwd=ROOT, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, encoding="utf-8", errors="replace")
    if proc.returncode:
        print(proc.stdout, file=sys.stderr)
        raise SystemExit(proc.returncode)
    return proc.stdout


def paper_audit(path, record=None):
    text = path.read_text(encoding="utf-8")
    checks = re.findall(r"^#check\s+(\S+)", text, re.M)
    reports = re.findall(r"^#print axioms\s+(\S+)", text, re.M)
    # #check sometimes uses an open namespace and #print the qualified name.
    if not checks or len(checks) != len(reports) or any(
        check != report and not report.endswith("." + check)
        for check, report in zip(checks, reports)
    ):
        raise SystemExit(f"{path.name}: unmatched #check and #print axioms commands")
    cmd = ("lake", "env", "lean", "-j2", path.relative_to(ROOT).as_posix())
    output = run(*cmd)
    results = AXIOM_REPORT.findall(output)
    if len(results) != len(reports):
        raise SystemExit(f"{path.name}: Lean returned {len(results)} of {len(reports)} reports")
    for requested, (name, deps) in zip(reports, results):
        if name != requested and not name.endswith("." + requested):
            raise SystemExit(f"{path.name}: expected {requested}, got {name}")
        unexpected = {d.strip() for d in deps.split(",") if d.strip()} - ALLOWED
        if unexpected:
            raise SystemExit(f"{path.name}: {name} depends on {sorted(unexpected)}")
    summary = f"{len(results)} type and axiom checks passed."
    if record is not None:
        record.extend(["> " + " ".join(cmd), output.rstrip(), summary, ""])
    print(" ", summary, flush=True)
    return len(results)


def main(*, save_record=False):
    source_check()
    record = [] if save_record else None
    output = run("lake", "build")
    build = output.strip().splitlines()[-1]
    print(build)
    warnings = sorted({line for line in output.splitlines() if line.startswith("warning:")})
    if warnings:
        print(f"  {len(warnings)} distinct build warnings; run lake build to view them.")
    if record is not None:
        record.extend([run("lake", "env", "lean", "--version").strip(),
                       "Source scan passed.", "", "> lake build", build,
                       f"{len(warnings)} distinct build warnings.", *warnings, ""])
    output = run("lake", "env", "lean", "-j2", "Audit/All.lean")
    if "Axiom audit passed for" not in output:
        raise SystemExit("Missing global audit result")
    print(output.rstrip())
    if record is not None:
        record.extend(["> lake env lean -j2 Audit/All.lean", output.rstrip(), ""])
    files = sorted(p for p in AUDIT.glob("*.lean") if p.stem != "All")
    for paper in PAPERS:
        if AUDIT / (paper + ".lean") not in files:
            raise SystemExit(f"Missing audit file for {paper}")
    prefixes = ("NonAffineSinkhorn",)
    def order(path):
        return next((i for i, p in enumerate(prefixes) if path.stem.startswith(p)), len(prefixes))
    total = sum(paper_audit(path, record) for path in sorted(files, key=order))
    summary = f"All audits passed: {total} paired commands, including repeated checks."
    print(summary)
    if record is not None:
        # Only publish a new report once every audit has succeeded.
        path = AUDIT / "results.txt"
        path.write_text("\n".join([*record, summary, ""]), encoding="utf-8")
        print(f"Saved Lean outputs to {path.relative_to(ROOT)}.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record", action="store_true",
                        help="Save the build summary, distinct warnings and Lean audit outputs in Audit/results.txt.")
    main(save_record=parser.parse_args().record)
