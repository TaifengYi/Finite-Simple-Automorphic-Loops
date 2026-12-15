#!/usr/bin/env python3
"""Check recorded evidence against this source tree using Python 3.11+.

This is a consistency check. It does not execute Lean, authenticate authors,
or replace rebuilding and running the kernels.
"""
from __future__ import annotations

import json
import re

from replay import BUNDLED, EXPECTED, TARGET
from verify import ALLOWED, CLAIM, NAMES, ROOT, SUPPLEMENTARY, fingerprint, read, require, sources


LOGS = ROOT / "docs" / "verification"
VERSIONS = ("4.37.0", "4.37.0-rc2")


def check_report(filename: str, *, comparison: bool, from_source: bool) -> None:
    data = json.loads((LOGS / filename).read_bytes())
    require(data["sandboxed"] is True and data["judgement"] == "accepted",
            f"{filename} lacks a sandboxed acceptance")
    report = data["report"]
    kernels = report["kernel_reports"]
    require(set(kernels) == BUNDLED and all(k["judgement"] == "success" for k in kernels.values()),
            f"{filename} expected success for all six checks")
    require(report["check_axioms"]["judgement"] == "success", f"{filename} axiom check failed")
    stages = ["resolve_dependencies"]
    if comparison:
        config = json.loads(read("comparator.json"))
        require(TARGET == CLAIM and config["theorem_names"] == [CLAIM]
                and config["permitted_axioms"] == ["propext", "Classical.choice", "Quot.sound"]
                and report["config"] == {**config, "definition_names": None},
                f"{filename} comparison settings differ")
        require(report["compare_statements"]["judgement"] == "success",
                f"{filename} declaration mismatch")
        stages.extend(["build_challenge", "build_solution", "export_challenge", "export_solution"])
    else:
        used = report["check_axioms"]["output"]["str"]["string"]
        require(used == "Uses axioms: propext, Classical.choice, Quot.sound",
                f"{filename} unexpected axioms")
        stages.append("build_report")
    expected = "success" if from_source else "skipped"
    require(all(report[k]["judgement"] == expected for k in stages),
            f"{filename} unexpected result at build or export stage")
    print(filename, "records sandboxed acceptance and six successful checks.")


def check_transcript(version: str, src: str, build: str | None) -> str:
    text = (LOGS / f"axioms-{version}.txt").read_text(encoding="utf-8")
    require(f"Lean (version {version}," in text and f"Lean source SHA-256 {src}\n" in text,
            f"Version or Lean sources differ in the {version} transcript")
    if build is not None:
        require(f"Lean source and build configuration SHA-256 {build}\n" in text,
                f"The build inputs do not match the {version} transcript")
    found = re.findall(r"^'([^']+)' depends on axioms: \[([^\]]+)\]$", text, re.M)
    require([n for n, _ in found] == [*NAMES, *SUPPLEMENTARY],
            f"Different set of declarations in the {version} transcript")
    for name, raw in found:
        used = set(raw.split(", "))
        require(used <= ALLOWED and (name != CLAIM or used == ALLOWED),
                f"Unexpected axioms in {version} for {name}")
    if version == "4.37.0":
        n, h = EXPECTED["Challenge"]
        require(f"Bytes {n}\nSHA-256 {h}\n" in text, "Stable Challenge digest differs")
    proof = re.search(r"^Solution import closure SHA-256 ([0-9a-f]{64})$", text, re.M)
    if proof is None:
        raise SystemExit(f"Missing import closure in the {version} transcript")
    print(version, "matches the Lean sources and", len(found), "recorded axiom checks.")
    return proof.group(1)


def main() -> None:
    version = read("lean-toolchain").strip().removeprefix("leanprover/lean4:v")
    require(version in VERSIONS, "This compiler was not used for the recorded runs")
    paths = sources()
    src = fingerprint(paths)
    build = fingerprint(paths + [ROOT / p for p in ("lean-toolchain", "lakefile.toml",
                                                     "lake-manifest.json", "comparator.json")])
    closure = set()
    for v in VERSIONS:
        closure.add(check_transcript(v, src, build if v == version else None))
        check_report(f"lean-{v}.json", comparison=True, from_source=True)
    require(len(closure) == 1, "Import closures differ between compilers")
    check_report("archive.json", comparison=True, from_source=False)
    for name in ("even-order", "supplement"):
        check_report(name + ".json", comparison=False, from_source=False)
    print("Build inputs match the recorded run for", version)
    print("For a new proof check, run the commands in docs/VERIFICATION.md.")


if __name__ == "__main__":
    main()
