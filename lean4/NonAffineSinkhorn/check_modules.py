"""Run the stock Lean checker in one fresh process per nonempty local module.

Run after the Lake build: lake env python -B -X utf8 NonAffineSinkhorn/check_modules.py
The entry module only contains public imports. The separate Replay.lean
driver covers that entry as well, starting with no local imports.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
ENTRY = "Formalization.NonAffineSinkhorn"
IMPORT = re.compile(r"^(?:public )?import (Formalization[.\w]*)", re.M)


def targets():
    found, pending = set(), [ENTRY]
    while pending:
        mod = pending.pop()
        if mod in found:
            continue
        found.add(mod)
        src = ROOT.joinpath(*mod.split(".")).with_suffix(".lean").read_text("utf-8")
        pending.extend(IMPORT.findall(src))
    log = Path(__file__).with_name("Replay.log").read_text("utf-8")
    records = re.findall(r"^OK (\S+): (\d+)$", log, re.M)
    if len(records) != len(found) or {m for m, _ in records} != found:
        raise SystemExit("Replay.log and the source import tree differ")
    if {m for m, n in records if int(n) == 0} != {ENTRY}:
        raise SystemExit("Recheck the import-only entry and nonempty modules")
    return sorted(found - {ENTRY})


def run_one(mod):
    cmd = ["leanchecker", "-v", mod]
    r = subprocess.run(cmd, cwd=ROOT, env={**os.environ, "LEAN_NUM_THREADS": "1"},
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT, encoding="utf-8")
    if r.returncode or r.stdout.strip() != "replaying " + mod:
        raise RuntimeError(f"{mod}: exit {r.returncode}\n{r.stdout}")
    return f"> {' '.join(cmd)}\n{r.stdout.strip()}\nexit code 0\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=1, help="Number of concurrent checker processes")
    parser.add_argument("--record", action="store_true", help="Save Leanchecker.log after success")
    args = parser.parse_args()
    modules = targets()
    print(f"Stock leanchecker: {len(modules)} separate processes, up to {args.jobs} concurrent.",
          flush=True)
    report = []
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        for i, output in enumerate(pool.map(run_one, modules), 1):
            report.append(output)
            if i % 50 == 0:
                print(f"{i} passed", flush=True)
    summary = f"All {len(modules)} nonempty project modules passed stock leanchecker."
    if args.record:
        Path(__file__).with_name("Leanchecker.log").write_bytes(
            "\n".join([*report, summary, ""]).encode("utf-8"))
    print(summary)


if __name__ == "__main__":
    main()
