"""Replay the independent manuscript checks with GAP and Python 3.11+."""
from pathlib import Path
import difflib
import os
import subprocess
import sys


ROOT = Path(__file__).resolve().parents[1] / "docs" / "audit"
CHECKS = (
    "Automorphic_Loops_Certificates.g",
    "MS-audit1.g",
    "MS-audit2.g",
    "MS-audit2-roots.py",
    "MS-audit3.g",
    "MS-audit3-roots.py",
)


def replay(file: Path) -> None:
    if file.suffix == ".g":
        command = [os.environ.get("GAP", "gap"), "-q", "-x", "72", file.name]
    else:
        command = [sys.executable, file.name]
    process = subprocess.run(command, cwd=ROOT, stdin=subprocess.DEVNULL,
                             stdout=subprocess.PIPE, check=True)
    expected = file.with_suffix(".log").read_bytes()
    if process.stdout != expected:
        print("".join(difflib.unified_diff(expected.decode().splitlines(True),
                                            process.stdout.decode().splitlines(True),
                                            fromfile=file.stem + ".log",
                                            tofile="current run")), file=sys.stderr)
        raise SystemExit(f"Transcript differs for {file.name}")
    print(f"Matched {file.name}", flush=True)


if __name__ == "__main__":
    for name in CHECKS:
        replay(ROOT / name)
