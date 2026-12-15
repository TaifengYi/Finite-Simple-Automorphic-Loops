#!/usr/bin/env python3
"""Export the comparison statement, proof, even case or supplementary targets.

Build the appropriate module first. This uses the primitive and axiom order
from Lake's Comparator in Lean 4.37.0. The proof exports include all
declarations used for replay, including dependencies in Mathlib.
Challenge exports only the comparison problem with its deliberate hole.
"""
from __future__ import annotations

import argparse
from hashlib import sha256
import json
import lzma
from pathlib import Path
import subprocess

from check_statement import PRIMITIVES
from verify import ROOT, CLAIM, SUPPLEMENTARY

TARGETS = {
    "Challenge": [CLAIM],
    "Solution": [CLAIM],
    "Palomar.Even": ["Palomar.Loop.associative_of_even"],
    "Supplement": list(SUPPLEMENTARY),
}


def export(module: str, dest: Path) -> None:
    cfg = json.loads((ROOT / "comparator.json").read_text(encoding="utf-8"))
    targets = (["Quot", "Quot.mk", "Quot.lift", "Quot.ind"]
               + TARGETS[module] + cfg["permitted_axioms"] + PRIMITIVES)
    digest = sha256()
    length = 0
    # Exclusive creation keeps a previous export intact.
    with (lzma.open(dest, "xb", preset=4) if dest.suffix == ".xz" else dest.open("xb")) as stream:
        with subprocess.Popen(["lake", "env", "leanexport", module, "--", *targets],
                              cwd=ROOT, stdout=subprocess.PIPE) as proc:
            assert proc.stdout is not None
            try:
                while block := proc.stdout.read(1 << 20):
                    digest.update(block)
                    length += len(block)
                    stream.write(block)
            except BaseException:
                proc.kill()
                raise
            if proc.wait() != 0 or length == 0:
                raise SystemExit(f"Export failed. Discard the partial file {dest}")
    print(f"{module} exported to {dest}")
    print("Uncompressed bytes", length)
    print("Uncompressed SHA-256", digest.hexdigest())


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("module", choices=tuple(TARGETS))
    p.add_argument("dest", type=Path, help="New NDJSON file. Use .xz for streaming compression.")
    args = p.parse_args()
    export(args.module, args.dest)
