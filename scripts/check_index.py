#!/usr/bin/env python3
"""Match the preprint to the Lean sources and check the independent proofs."""
import argparse
import json
from collections import Counter
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
DOCS = ROOT / "docs"
OUTPUT = DOCS / "DECLARATIONS.md"
RESULT = re.compile(r"\\begin\{(theorem|lemma|proposition|corollary|example)\}"
                    r"(?:\[[^\n]*\])?\\label\{([^}]+)\}")
INDEX = DOCS / "declarations.json"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def numbers(tex):
    """Read the section and theorem counters in the self-contained paper."""
    titles = {}
    counts = Counter()
    for section, part in enumerate(tex.split(r"\section{")[1:], 1):
        for kind, key in RESULT.findall(part):
            counter = "A" if section == 9 else str(section)
            # Both parts occupy the original number 6.1 in the preprint.
            if key != "squares:transport":
                counts[counter] += 1
            suffix = {"squares:orbit": "a", "squares:transport": "b"}.get(key, "")
            if section in (1, 8) or kind == "example":
                continue
            name = kind.capitalize()
            titles[key] = f"{name} {counter}.{counts[counter]}{suffix}"
    return titles


def link(path, name):
    short = re.escape(name.rsplit(".", 1)[-1])
    pattern = rf"\b(?:theorem|lemma|def)\s+(?:[\w.]+\.)?{short}\b"
    if name == "Ternary.Laws.zero_comp":  # projection from the structure
        pattern = r"^\s+zero_comp\s*:"
    lines = (ROOT / path).read_text(encoding="utf-8").splitlines()
    hits = [i for i, line in enumerate(lines, 1) if re.search(pattern, line)]
    require(len(hits) == 1, f"Expected one source location for {name} in {path}, got {hits}")
    return f"[`Palomar.{name}`](../{path}#L{hits[0]})"


def glossary(data):
    """Locate the definitions used by the glossary and check their applications."""
    sources = {
        "left": "Basic", "right": "Basic", "mlt": "Basic", "inn": "InnerAction",
        "inversion": "Inversion", "label": "Labels", "coreStep": "InnerAction",
        "twist": "InnerRotation", "shiftInner": "OddTransport",
        "involutionSquares": "InnerSquare", "leftInner": "Diamond", "diamond": "Diamond",
    }
    items = [(symbol, expr, expr.split()[0].removeprefix("L."))
             for symbol, expr in data["glossary"].items()]
    require(len(items) == len(sources) and {n for _, _, n in items} == sources.keys(),
            "Check the twelve expressions in the notation table")
    lines = ["| Paper | Expression | Source |", "| --- | --- | --- |"]
    checks = ["section", "variable {Q : Type} (L : Palomar.Loop Q) (ha : L.Automorphic) (x y c z : Q)"]
    for symbol, expr, name in items:
        location = link(f"Palomar/{sources[name]}.lean", "Loop." + name)
        lines.append(f"| {symbol} | `{expr}` | {location} |")
        checks.append("#check " + expr)
    checks.append("end")
    return "\n".join(lines), "\n".join(checks)


def index():
    tex = (DOCS / "Proof.tex").read_text(encoding="utf-8")
    titles = numbers(tex)
    rows = {}
    names = []
    data = json.loads(INDEX.read_text(encoding="utf-8"))
    for key, modules in data["results"].items():
        require(key in titles and key not in rows, f"Unexpected row {key}")
        current = rows[key] = []
        for module, entries in modules.items():
            require(entries, f"Missing declarations for {module}")
            for name in entries:
                names.append("Palomar." + name)
                current.append(link(f"Palomar/{module}.lean", name))
    require(list(rows) == list(titles) and len(rows) == 46, "Incomplete or reordered result list")
    require(len(names) == len(set(names)) == 93, "Check the number of distinct declarations")
    require(titles["squares:orbit"] == "Lemma 6.1a" and titles["squares:transport"] == "Lemma 6.1b"
            and titles["squares:odd"] == "Lemma 6.3" and titles["squares:translations"] == "Theorem 6.6",
            "Section 6 numbering changed")
    for key, name in [("intro:lagrange", "lagrange"), ("outlook:cauchy", "exists_elementOrder_eq_prime")]:
        require(tex.count(r"\label{" + key + "}") == 1 and
                ("#print axioms " + name) in (DOCS / "CONSEQUENCES.md").read_text(encoding="utf-8"),
                f"Check the corollary entry for {key}")
    for file in ("DIHEDRAL.md", "SECTION6.md", "EXAMPLES.md", "CONSEQUENCES.md"):
        require(f"docs/{file}" in tex, f"Missing pointer to {file}")
    table, checks = glossary(data)
    target = "finite_simple_automorphic_loop_is_group"
    doc = f"""# From the preprint to Lean

Theorem 1.1 is {link("Solution.lean", target)}.
It uses {link("Palomar/Main.lean", "kinyon")}. Theorems 1.3 and 1.4 restate
Proposition 3.3 and Theorem 6.6. The [separate Lean proofs](CONSEQUENCES.md) of Corollaries 1.2 and 8.1
are `Palomar.Loop.lagrange` and `Palomar.Loop.exists_elementOrder_eq_prime`.

The table links numbered results to declarations or fields used in their proofs.
The [Section 6 proofs](SECTION6.md) give the statements in the notation of the
revised paper, including both parts of Lemma 6.1. For Example 2.6 see
[the alternating group calculation](EXAMPLES.md). For Example 2.7 and the
counterexample to dropping simplicity in Lemma 6.3 see [the dihedral loops](DIHEDRAL.md).

Run `python3 scripts/check_index.py` to compare the labels in [the paper](Proof.tex)
with [the index data](declarations.json). Use `--write` to regenerate the links.
Use `--section6` after building the [listed dependencies](SECTION6.md)
to check the new proofs in isolation. After `lake build Solution`, use `--lean`
for the index, supplementary proofs and both corollaries.

## Lean glossary

Here `L` is the loop and `ha` is a proof of `L.Automorphic`. The set
`L.involutionSquares` generates $Y$.

{table}

## Results

Lemma 5.1 in the paper starts from the fixed subloop. The Lean proof uses
maximality of the stabilizer to establish the normalizer equality first. The
[separate checks](EXAMPLES.md) also verify the fixed subloop proof.

| Result | Lean declarations |
| --- | --- |
"""
    for key, links in rows.items():
        doc += f"| {titles[key]} | {'<br>'.join(links)} |\n"
    doc += r"""
## Reading the proofs

* In Lemma 3.1 both products appear in the proof of `biaffine_simple`. In Lemma 5.1
  the library first proves the normalizer equality by maximality. A fixed point
  $x$ then has $L_x$ in the centralizer and hence in $H$, forcing $x=e$.
  The [independent check](EXAMPLES.md) uses the paper's fixed subloop argument.
* The two parts of Lemma 6.1 are in [SECTION6.md](SECTION6.md). The proof of
  `orbit_at_pair` also handles negative powers. The auxiliary permutation
  $\rho_i$ in 6.1b is the inverse of the corresponding permutation in
  `InnerEven.lean`. The point identities of Lemma 6.2 appear together in
  `shift_at_pair`. The proof of `shift_centralizes_rotations` uses the square
  identity directly, without a simplicity assumption.
* For Lemma 6.3 the library derives noncommutativity from nontrivial inversion,
  simplicity and an involution distinct from the identity. See
  `shift_odd_of_nontrivial_inversion` for the combined statement. The identity
  in Proposition 6.4 follows by taking the inverse of `square_step_commutator`
  and using `square_step_exchange`. See `exchange_at_pair` and `exchange_central`.
* In Lemma 7.1 the library proves commutation before imposing $L_c^2=1$.
  For Lemma 7.2 the existence of the rotation, the power formulas and injectivity
  of $P$ give the bijection and order equality. Both divisibilities of Lemma 7.6
  occur in `inverse_pair_coprime`.
* In Appendix A, `Diamond.lean` proves the group laws for the auxiliary addition.
  The field `Ternary.Laws.add_mem` supplies closure. Proposition A.12 includes the
  one-element loop in its associativity statement. The paper then deduces order
  two in the nontrivial case.

## Finite group results

| Result | Source |
| --- | --- |
| Baer–Suzuki | [BaerSuzuki.lean](../vendor/CFSG/GroupTheory/BaerSuzuki.lean) |
| Glauberman's Z-star theorem | [ZStar.lean](../vendor/CFSG/LocalAnalysis/ZStar.lean) |
| Feit–Thompson | [OddOrderTheorem.lean](../vendor/CFSG/FeitThompson/OddOrderTheorem.lean) |
"""
    return doc, ["Palomar." + target, "Palomar.kinyon", *names], checks


def check_lean(source, expected):
    result = subprocess.run(["lake", "env", "lean", "--stdin"], input=source, cwd=ROOT,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    print(result.stdout, end="")
    require(result.returncode == 0, "Lean failed")
    records = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", result.stdout)
    require([n for n, _ in records] == expected, "Missing or unexpected axiom report")
    for name, body in records:
        require({a.strip() for a in body.split(",")} <= AXIOMS, f"Check axioms for {name}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="regenerate docs/DECLARATIONS.md")
    parser.add_argument("--section6", action="store_true", help="check the revised examples and Section 6")
    parser.add_argument("--lean", action="store_true", help="requires lake build Solution")
    args = parser.parse_args()
    doc, names, checks = index()
    if args.write:
        OUTPUT.write_text(doc, encoding="utf-8")
    require(OUTPUT.read_text(encoding="utf-8") == doc, "Stale declaration links. Use --write.")
    print("Source links checked for Theorem 1.1, all 46 results and the 12 glossary entries.")
    if args.section6 or args.lean:
        for filename, namespace, expected in [
            ("DIHEDRAL.md", "DihedralExamples", [
                "inverse_rows", "reflections", "fixed_row", "extension_at_six",
                "overlapping_cosets", "product_failure", "automorphic", "kernel_normal",
                "involution", "displacement", "square_apply", "shift_eq_square",
                "gap_apply", "k_apply", "order_six", "order_sixteen"]),
            ("SECTION6.md", "Loop", [
                "shift_centralizes_rotations", "exchange_central", "squares_fix", "orbit_factor",
                "shift_at_pair", "exchange_at_pair", "translation_squares",
                "shift_odd_of_nontrivial_inversion", "orbit_at_pair", "coordinates_at_pair"]),
        ]:
            source = (DOCS / filename).read_text(encoding="utf-8")
            blocks = re.findall(r"^```lean\n(.*?)^```$", source, re.S | re.M)
            require(len(blocks) == 1, f"Expected one Lean block in {filename}")
            require(not re.search(r"\b(sorry|admit|axiom|native_decide|ofReduceBool)\b", blocks[0]),
                    f"Review proofs in {filename}")
            check_lean(blocks[0], [f"Palomar.{namespace}.{n}" for n in expected])
        print("Checked the dihedral loops and every numbered result in Section 6.")
    if args.lean:
        queries = "".join(f"#print axioms {n}\n" for n in names)
        check_lean("import Solution\n" + checks + "\n" + queries, names)
        examples = (DOCS / "EXAMPLES.md").read_text(encoding="utf-8")
        blocks = re.findall(r"^```lean\n(.*?)^```$", examples, re.S | re.M)
        require(len(blocks) == 3, "Expected the two examples and Lemma 5.1")
        check_lean(blocks[0], ["EditorialChecks.example_permutations",
                               "EditorialChecks.group_calculation"])
        check_lean(blocks[1], [f"Palomar.OrderEight.{n}" for n in
                              ("factorization", "displacement_apply", "kernel_central", "order_eight")])
        check_lean(blocks[2], ["EditorialChecks.fixed_and_normalizer"])
        extra = (DOCS / "CONSEQUENCES.md").read_text(encoding="utf-8")
        proofs = re.findall(r"^```lean\n(.*?)^```$", extra, re.S | re.M)
        require(len(proofs) == 1, "Expected one Lean file proving the two corollaries")
        check_lean(proofs[0], [f"Palomar.Loop.{n}" for n in
                               ("lagrange", "exists_elementOrder_eq_prime", "cauchy")])
        print("Checked the glossary, index, the additional examples, fixed subloop proof and both corollaries.")


if __name__ == "__main__":
    main()
