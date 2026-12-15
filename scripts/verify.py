#!/usr/bin/env python3
"""Build the two independent modules, check the proof and report toolchain alignment.

Run from any directory with Python 3.11 or newer and the project's Lean toolchain.
Only the optional Comparator stage requires a Linux host with Bubblewrap.
"""
from __future__ import annotations

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import tomllib

ROOT = Path(__file__).resolve().parents[1]
CLAIM = "Palomar.finite_simple_automorphic_loop_is_group"
NAMES = (
    CLAIM,
    "Palomar.kinyon",
    "Palomar.Loop.isGroup_of_finite_simple_automorphic",
    "Palomar.Loop.associative_of_finite_simple_automorphic",
    "Palomar.Loop.associative_of_even",
    "Palomar.Loop.associative_of_exponent_two",
    "Palomar.Loop.simple_iff_normal",
    "CFSG.BaerSuzuki.baer_suzuki_iff",
    "CFSG.ZStar.glauberman_zStar",
    "CFSG.FeitThompson.isSolvable_of_odd_natCard",
)
SUPPLEMENTARY = (
    "Palomar.Loop.fixed_transitive",
    "Palomar.Loop.fusion",
    "Palomar.Diagonal.FourCoset.centralize",
    "Palomar.Diagonal.no_four_coset",
    "Palomar.Diagonal.full_diagonal_displacement",
    "Palomar.Diagonal.SplitsFour.no_odd",
    "Palomar.Diagonal.nonconstant_fourth_power",
    "Palomar.Loop.outer_class",
    "Palomar.Loop.almost_simple",
    "Palomar.Loop.LocalAction.descent",
    "Palomar.Loop.LocalAction.strict_descent",
    "Palomar.Loop.LocalAction.strict_descent_multi",
    "Palomar.Loop.OrbitData.project",
    "Palomar.Loop.OrbitData.not_alternating",
    "Palomar.Loop.OrbitData.not_psl2_section",
    "Palomar.Loop.ClassAction.power_test",
    "Palomar.Loop.ClassAction.product_test",
    "Palomar.Character.stabilizer_constraints",
    "Palomar.Character.not_prime_of_selfDual",
    "Palomar.Manuscript.no_special_representative",
    "Palomar.Manuscript.lift_inner_action",
    "Palomar.Manuscript.representative_independence",
    "Palomar.Manuscript.fieldAction_nontrivial",
    "Palomar.Manuscript.subgeometry_bound",
    "Palomar.Manuscript.field_order_bound",
    "Palomar.Manuscript.centralizer_blocks",
    "Palomar.Manuscript.field_order_example",
    "Palomar.Manuscript.fixed_representative",
    "Palomar.Manuscript.norm_scalar_fixed",
    "Palomar.Manuscript.span_of_fixed",
    "Palomar.Manuscript.fixed_basis",
    "Palomar.Manuscript.semilinear_normal_form",
    "Palomar.Manuscript.lang_solution_fixed",
)
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def require(ok: bool, reason: str) -> None:
    if not ok:
        raise SystemExit(reason)


def run(*args: str, stdin: str | None = None, capture: bool = False) -> str:
    print("$", *args, flush=True)
    p = subprocess.run(args, cwd=ROOT, input=stdin, text=True, check=True,
                       stdout=subprocess.PIPE if capture else None)
    if p.stdout:
        print(p.stdout, end="")
    return p.stdout or ""


def read(path: str) -> str:
    return (ROOT / path).read_text(encoding="utf-8")


def statement(src: str) -> str:
    start = src.index("theorem " + CLAIM.split(".")[-1])
    return src[start:src.index(" := by", start)]


def sources() -> list[Path]:
    result = []
    for folder, dirs, filenames in os.walk(ROOT):
        dirs[:] = [d for d in dirs if d not in {".git", ".lake"}]
        result.extend(Path(folder) / f for f in filenames if f.endswith(".lean"))
    return sorted(result)


def fingerprint(paths: list[Path]) -> str:
    """Hash the UTF-8 sha256sum listing in relative path order."""
    digest = sha256()
    for path in sorted(paths):
        name = path.relative_to(ROOT).as_posix()
        entry = f"{sha256(path.read_bytes()).hexdigest()}  {name}\n"
        digest.update(entry.encode("utf-8"))
    return digest.hexdigest()


def source_checks() -> str:
    # These quick source checks are specific to this tree. The kernel and
    # Comparator make the substantive checks on the elaborated declarations.
    conf = json.loads(read("comparator.json"))
    require(conf == {"challenge_module": "Challenge", "solution_module": "Solution",
                     "theorem_names": [CLAIM], "permitted_axioms": conf["permitted_axioms"]}
            and set(conf["permitted_axioms"]) == ALLOWED, "Unexpected Comparator configuration")
    challenge = read("Challenge.lean")
    require(len(challenge.encode()) <= 102400 and len(challenge.splitlines()) <= 1000,
            "Oversized Challenge")
    require(statement(challenge) == statement(read("Solution.lean")), "Source statements differ")
    imports = re.findall(r"^(?:public )?import (\S+)", challenge, re.M)
    require(imports and all(s.startswith("Mathlib.") for s in imports),
            "Unexpected Challenge dependency")
    forbidden = re.compile(r"\b(?:sorry|admit|sorryAx|axiom|native_decide|ofReduceBool|ofReduceNat)\b")
    paths = sources()
    for path in paths:
        require(not path.is_symlink(), f"Symlink at {path}")
        code = path.read_text(encoding="utf-8")
        require(len(code.splitlines()) <= 10000, f"Oversized source {path}")
        require(bool(re.search(r"^module\b", code, re.M)), f"Module header absent in {path}")
        if path == ROOT / "Challenge.lean":
            require(forbidden.findall(code) == ["sorry"], "Unexpected Challenge body")
        else:
            require(not forbidden.search(code), f"Review proof source {path}")
            require(not re.search(r"^.*?\bimport (?:all )?Challenge\b", code, re.M),
                    f"Proof source imports Challenge in {path}")
    print(f"Checked {len(paths)} sources. Statement texts match. Only Challenge has a hole.")
    print("Lean source SHA-256", fingerprint(paths))
    inputs = [ROOT / f for f in ("lean-toolchain", "lakefile.toml", "lake-manifest.json",
                                 "comparator.json")]
    print("Lean source and build configuration SHA-256", fingerprint(paths + inputs))
    manifest = json.loads(read("lake-manifest.json"))
    for dep in manifest["packages"]:
        require(dep["type"] == "git" and re.fullmatch(r"[0-9a-f]{40}", dep["rev"])
                and re.fullmatch(r"https://github\.com/[\w.-]+/[\w.-]+", dep["url"]),
                f"Review dependency {dep['name']}")
    mathlib = next(p for p in manifest["packages"] if p["name"] == "mathlib")
    cfg = tomllib.loads(read("lakefile.toml"))
    req = next(d for d in cfg["require"] if d["name"] == "mathlib")
    require(mathlib["rev"] == req["rev"] and mathlib["url"] == req["git"],
            "Lakefile and manifest disagree on Mathlib")
    print("Pinned Mathlib", mathlib["rev"])
    return mathlib["rev"]


def check_toolchain(mathlib: str, strict: bool) -> None:
    target = ROOT / ".lake/packages/mathlib"
    require(target.is_dir(), "Fetch the pinned dependencies with Lake first")
    revision = run("git", "-C", str(target), "rev-parse", "HEAD", capture=True).strip()
    require(revision == mathlib, "Installed Mathlib revision differs from manifest")
    dependencies = json.loads(read("lake-manifest.json"))["packages"]
    pinned = json.loads((target / "lake-manifest.json").read_text(encoding="utf-8"))["packages"]
    def identity(d: dict) -> tuple:
        return d["name"], d["url"], d["rev"], d.get("subDir")
    require(sorted(identity(d) for d in dependencies if d["name"] != "mathlib")
            == sorted(identity(d) for d in pinned), "Unexpected Mathlib dependency closure")
    for d in dependencies:
        folder = target.parent / d["name"]
        head = subprocess.check_output(["git", "-C", folder, "rev-parse", "HEAD"], text=True)
        require(head.strip() == d["rev"], f"Installed revision differs for {d['name']}")
        subprocess.run(["git", "-C", folder, "diff", "--quiet", "HEAD", "--"], check=True)
    print(f"Checked all {len(dependencies)} dependency revisions and tracked files.")
    project = read("lean-toolchain").strip()
    lean = run("lake", "env", "lean", "--version", capture=True)
    expected = project.split(":v")[-1]
    require(f"version {expected}," in lean, f"Use toolchain {project}")
    ml = (target / "lean-toolchain").read_text(encoding="utf-8").strip()
    print("Project", project, " / Mathlib", ml)
    if project != ml:
        msg = "This build uses a different compiler from Mathlib. Palomar requires an exact match."
        require(not strict, msg)
        print(msg)


def check_headers() -> None:
    """Read the actual imports with Lean's parser, including the separate statement."""
    paths = sources()
    prefix = run("lake", "env", "lean", "--print-prefix", capture=True).strip()
    lean = Path(prefix) / "bin" / ("lean.exe" if os.name == "nt" else "lean")
    graph: dict[str, set[str]] = {}
    files: dict[str, Path] = {}
    for i in range(0, len(paths), 64):
        batch = paths[i:i+64]
        data = subprocess.check_output([lean, "--deps-json", *batch], cwd=ROOT, text=True)
        for path, entry in zip(batch, json.loads(data)["imports"], strict=True):
            require(not entry["errors"] and entry["result"]["isModule"],
                    f"Lean rejected the module header in {path}")
            folder = ROOT / "vendor" if path.is_relative_to(ROOT / "vendor") else ROOT
            name = ".".join(path.relative_to(folder).with_suffix("").parts)
            require(name not in graph, f"Duplicate module name {name}")
            files[name] = path
            graph[name] = {imp["module"] for imp in entry["result"]["imports"]}
    require(all(m == "Init" or m.startswith("Mathlib.") for m in graph["Challenge"]),
            "Unexpected dependency in Challenge header")

    def local_closure(root: str) -> set[str]:
        seen = set()
        todo = [root]
        while todo:
            name = todo.pop()
            if name in seen:
                continue
            if name not in graph:
                require(name.split(".")[0] in {"Init", "Std", "Lean", "Mathlib"},
                        f"Unaccounted import {name}")
                continue
            seen.add(name)
            todo.extend(graph[name])
        return seen

    proof = local_closure("Solution")
    extra = local_closure("Supplement") - proof
    require("Challenge" not in proof | extra and "Supplement" not in proof,
            "The comparison or supplementary module leaked into the proof")
    require(proof | extra | {"Challenge"} == set(graph), "Unaccounted source module")
    vendor = {m for m in graph if m.startswith("CFSG.")}
    require(vendor <= proof, "Unused third-party source module")
    print("Solution import closure SHA-256", fingerprint([files[name] for name in proof]))
    print(f"Lean parsed {len(graph)} headers. Solution reaches {len(proof)} local modules "
          f"including {len(vendor)} group proof modules. Supplement adds {len(extra)}.")


def axiom_checks(*, supplementary: bool = False) -> None:
    names = SUPPLEMENTARY if supplementary else NAMES
    commands = ("module\nimport Supplement\n" if supplementary else """module
import Solution
import CFSG.GroupTheory.BaerSuzuki
import CFSG.LocalAnalysis.ZStar
import CFSG.FeitThompson.OddOrderTheorem
""") + "".join(f"#print axioms {name}\n" for name in names)
    result = run("lake", "env", "lean", "--stdin", stdin=commands, capture=True)
    for name in names:
        match = re.search(r"'" + re.escape(name) + r"' depends on axioms: \[([^\]]*)\]", result)
        require(match is not None, f"Missing axiom report for {name}")
        used = {ax.strip() for ax in match.group(1).split(",")}
        require(used <= ALLOWED, f"Unpermitted axioms for {name} {used - ALLOWED}")
    print("All", len(names), "declarations passed the axiom check.")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-only", action="store_true", help="Run only the static checks")
    parser.add_argument("--registry", action="store_true", help="Require the exact Mathlib toolchain")
    parser.add_argument("--supplement", action="store_true", help="Build the optional library too")
    parser.add_argument("--compare", action="store_true", help="Also run Lake Comparator locally")
    parser.add_argument("--paranoid", action="store_true", help="Run Comparator with all bundled kernels")
    args = parser.parse_args()
    if args.source_only and (args.registry or args.supplement or args.compare or args.paranoid):
        parser.error("--source-only cannot be combined with build options")
    mathlib = source_checks()
    if args.source_only:
        return
    run("lake", "build", "Solution", "Challenge", *(["Supplement"] if args.supplement else []))
    check_toolchain(mathlib, args.registry)
    check_headers()
    axiom_checks()
    if args.supplement:
        axiom_checks(supplementary=True)
    if args.compare or args.paranoid:
        run("lake", "comparator", *(["--paranoid"] if args.paranoid else []))


if __name__ == "__main__":
    main()
