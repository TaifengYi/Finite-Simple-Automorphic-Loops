#!/usr/bin/env python3
"""Compare the selected Lean proofs against the pinned Git tree, without modifying it.

Usage: python3 scripts/vendor_inventory.py /path/to/AxiomMath-CFSG [--changes]
A partial clone is sufficient if it contains the upstream commit and tree objects.
"""
import argparse
from collections import Counter
from hashlib import sha1
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1] / "vendor"
PIN = "b74053fde8c09f763d5537cedc5270ef8a8676b0"
NEW = {"CFSG/FeitThompsonImports.lean",
       "CFSG/ThirdParty/QiuzhenCFSG/FeitThompson/PFsection3/PFsection3_5First.lean"}


def git_id(data: bytes) -> str:
    # This is Git's own blob format for SHA-1 repositories.
    return sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkout", type=Path)
    parser.add_argument("--changes", action="store_true")
    args = parser.parse_args()
    files = sorted(p.relative_to(ROOT).as_posix() for p in ROOT.rglob("*.lean"))
    other = ["LICENSE", "CFSG/ThirdParty/README.md", "CFSG/ThirdParty/QiuzhenCFSG/LICENSE"]
    paths = files + other
    entries = {}
    for i in range(0, len(paths), 140):
        tree = subprocess.check_output(["git", "ls-tree", "-z", "--full-tree", PIN,
                                        "--", *paths[i:i+140]], cwd=args.checkout)
        for entry in tree.decode().split("\0"):
            if entry:
                meta, name = entry.split("\t", 1)
                entries[name] = meta.split()[2]
    if set(paths) - set(entries) != NEW:
        raise SystemExit(f"Unexpected files absent upstream: {set(paths) - set(entries)}")
    stats = Counter()
    for name in paths:
        data = (ROOT / name).read_bytes()
        if name in NEW:
            state = "added"
        elif git_id(data) == entries[name]:
            state = "unchanged"
        else:
            state = "modified"
            if not data.startswith((b"/- Adapted from AxiomMath/CFSG", b"/- Split from AxiomMath/CFSG")):
                raise SystemExit(f"Unmarked change in {name}")
        if name in other and state != "unchanged":
            raise SystemExit(f"Upstream attribution was changed in {name}")
        if args.changes and state != "unchanged":
            print(state, name)
        if name.endswith(".lean"):
            stats[state] += 1
    print("AxiomMath/CFSG", PIN)
    print("Lean sources", len(files), dict(stats))
    print("Both license files and the upstream third-party inventory match.")


if __name__ == "__main__":
    main()
