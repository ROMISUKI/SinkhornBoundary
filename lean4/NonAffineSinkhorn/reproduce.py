"""Reproduce the audits and kernel replay inside the standalone release."""

from hashlib import sha256
from pathlib import Path
import subprocess
import sys


HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
AUDIT = ROOT / "Audit"


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def verify_files():
    manifest = ROOT / "SHA256SUMS"
    require(manifest.is_file(), "Run this script in the extracted NonAffineSinkhorn-Lean4 project.")
    listed = set()
    for line in manifest.read_text("utf-8").splitlines():
        expected, sep, rel = line.partition("  ")
        path = ROOT / rel
        require(sep and rel not in listed and ROOT in path.resolve().parents and path.is_file(),
                f"Invalid, repeated or missing file: {rel}")
        require(sha256(path.read_bytes()).hexdigest() == expected, f"SHA-256 mismatch: {rel}")
        listed.add(rel)
    require({"Formalization.lean", "lake-manifest.json", "Audit/verify.py",
             "NonAffineSinkhorn/Replay.lean", "NonAffineSinkhorn/Replay.log"} <= listed,
            "Missing required files in SHA256SUMS")
    require((ROOT / "Formalization.lean").read_text("utf-8").strip() == "import Formalization.NonAffineSinkhorn",
            "Expected the standalone project entry point")
    for directory in (ROOT / "Formalization", AUDIT, HERE):
        for path in directory.rglob("*.lean"):
            require(path.relative_to(ROOT).as_posix() in listed, f"Unlisted Lean file: {path}")
    print(f"SHA-256 verified for {len(listed)} files.", flush=True)


def main():
    verify_files()
    python = [sys.executable, "-B", "-X", "utf8"]
    subprocess.run([*python, "NonAffineSinkhorn/check_audit.py"], cwd=ROOT, check=True)
    subprocess.run([*python, "Audit/verify.py", "--record"], cwd=ROOT, check=True)
    actual = (AUDIT / "results.txt").read_text("utf-8")
    for log in ("CleanAudit.log", "Audit.log", "Direct.log"):
        expected = (HERE / log).read_text("utf-8-sig").strip()
        require(expected and expected in actual, f"Lean output differs from {log}; see Audit/results.txt")
    cmd = ["lake", "env", "lean", "-j2", "-M", "8192", "--run", "NonAffineSinkhorn/Replay.lean"]
    print(">", *cmd, flush=True)
    proc = subprocess.run(cmd, cwd=ROOT, stdout=subprocess.PIPE)
    result = AUDIT / "replay.txt"
    result.write_bytes(("\n> " + " ".join(cmd) + "\n").encode() + proc.stdout)
    require(proc.returncode == 0, f"Kernel replay exited with {proc.returncode}; see Audit/replay.txt")
    lines = proc.stdout.splitlines()
    require(lines and lines == (HERE / "Replay.log").read_bytes().splitlines(),
            "Kernel replay differs from Replay.log; see Audit/replay.txt")
    print(lines[-1].decode("utf-8"))
    print("All three audits and the kernel replay match the release records.")


if __name__ == "__main__":
    main()
