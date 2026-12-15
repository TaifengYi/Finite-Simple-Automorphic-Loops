#!/usr/bin/env python3
"""Check the exported Lean statement and proof, without a project build.

Needs Python 3.11+, Lean 4.37.0, Linux, env, Git and Bubblewrap.
No network access is needed once the official toolchain is installed.
"""
from __future__ import annotations

import argparse
from hashlib import sha256
import json
import lzma
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
TARGET = "Palomar.finite_simple_automorphic_loop_is_group"
BUNDLED = {"Lean default", "Lean paranoid", "lean4lean", "nanoda", "con-leche", "con-ron"}
EXPECTED = {
    "Challenge": (2506058, "cbffc5e2056da08d42108639f9cf3faefeac8a2f1bbe6d57d77b411a4480909d"),
    "Solution": (1239694237, "166588b1c981ffc5c6ed58e580dd859f98713dd5cad73457cbd7c62a9453e81f"),
}


def require(test: bool, msg: str) -> None:
    if not test:
        raise SystemExit(msg)


def unpack(module: str, path: Path) -> Path:
    limit, digest = EXPECTED[module]
    dest = path / (module + ".ndjson")
    n = 0
    h = sha256()
    with lzma.open(HERE / (module + ".ndjson.xz"), "rb") as f, dest.open("xb") as g:
        while chunk := f.read(1 << 20):
            n += len(chunk)
            require(n <= limit, f"{module} exceeds expected length")
            g.write(chunk)
            h.update(chunk)
    require((n, h.hexdigest()) == (limit, digest), f"Unmatched {module} bytes or hash")
    print(module, "SHA-256", digest, flush=True)
    return dest


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--report", type=Path, help="Save the raw Comparator JSON in a new file")
    parser.add_argument("--lean-only", action="store_true",
                        help="Check the statement, axioms and proof using just Lean's default kernel")
    args = parser.parse_args()
    if args.report is not None:
        require(not args.report.exists(), "Choose a new report filename")
    conf = json.loads((HERE / "comparator.json").read_bytes())
    require(conf == {
        "challenge_module": "Challenge", "solution_module": "Solution",
        "theorem_names": [TARGET], "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"]
    }, "Unexpected comparison settings")
    ver = subprocess.check_output(["lake", "--version"], cwd=HERE, text=True)
    print(ver.strip(), flush=True)
    require("(Lean version 4.37.0)" in ver, "Use the pinned release of Lean 4.37.0")
    with tempfile.TemporaryDirectory(prefix="kinyon-") as d:
        tmp = Path(d)
        require(shutil.disk_usage(tmp).free >= 1_300_000_000,
                "Provide at least 1.3 GB of free space via TMPDIR")
        challenge, solution = (unpack(m, tmp) for m in ["Challenge", "Solution"])
        cmd = ["lake", "comparator", "--challenge-from-export", str(challenge),
               "--solution-from-export", str(solution), "--json"]
        if not args.lean_only:
            cmd.append("--paranoid")
        print("Running sandboxed Comparator on", TARGET, flush=True)
        result = subprocess.run(cmd, cwd=HERE, stdout=subprocess.PIPE)
    if args.report is not None:
        with args.report.open("xb") as f:
            f.write(result.stdout)
    require(result.returncode == 0, f"Comparator failed with exit code {result.returncode}")
    data = json.loads(result.stdout)
    require(data["sandboxed"] is True and data["judgement"] == "accepted",
            "No sandboxed acceptance")
    report = data["report"]
    require(report["config"]["theorem_names"] == [TARGET], "Unexpected declaration")
    for key in ["compare_statements", "check_axioms"]:
        require(report[key]["judgement"] == "success", f"Failed step {key}")
    kernels = report["kernel_reports"]
    require(set(kernels) == ({"Lean default"} if args.lean_only else BUNDLED),
            "Unexpected set of kernel checks")
    for k in sorted(kernels):
        require(kernels[k]["judgement"] == "success", f"Failed kernel check {k}")
        print(k, "accepted")
    print("Statement comparison, axiom check and proof replay passed.")


if __name__ == "__main__":
    main()
