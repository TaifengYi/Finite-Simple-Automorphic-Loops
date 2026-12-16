#!/usr/bin/env python3
"""Link Appendix B to the proof sources and optionally check its names, examples and corollaries."""
import argparse
from collections import Counter
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
DOCS = ROOT / "docs"
OUTPUT = DOCS / "DECLARATIONS.md"
RESULT = re.compile(r"\\begin\{(theorem|lemma|proposition|corollary|example)\}"
                    r"(?:\[[^\n]*\])?\\label\{([^}]+)\}")
ROW = re.compile(r"^(?:\\ref\{([^}]+)\})? & \\lean\{(\w+)\} & (.*)\\\\$", re.M)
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
            counts[counter] += 1
            if section in (1, 8) or kind == "example":
                continue
            name = kind.capitalize()
            titles[key] = f"{name} {counter}.{counts[counter]}"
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


def glossary(tex):
    """Locate the definitions used by the glossary and check their applications."""
    sources = {
        "left": "Basic", "right": "Basic", "mlt": "Basic", "inn": "InnerAction",
        "inversion": "Inversion", "label": "Labels", "coreStep": "InnerAction",
        "twist": "InnerRotation", "shiftInner": "OddTransport",
        "involutionSquares": "InnerSquare", "leftInner": "Diamond", "diamond": "Diamond",
    }
    notation = tex.split(r"\subsection{Lean glossary}")[1].split(r"\subsection{Reading the index}")[0]
    items = re.findall(r"(\$[^$\n]+\$) & \\lean\{(L\.(\w+)[ \w]*)\}", notation)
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
    current = None
    for key, module, cells in ROW.findall(tex):
        if key:
            require(key in titles and key not in rows, f"Unexpected row {key}")
            current = rows[key] = []
        require(current is not None, "Missing initial result label")
        entries = re.findall(r"\\lean\{([\w.]+)\}", cells)
        require(entries, f"Missing declarations for {module}")
        for name in entries:
            names.append("Palomar." + name)
            current.append(link(f"Palomar/{module}.lean", name))
    require(list(rows) == list(titles) and len(rows) == 45, "Incomplete or reordered result list")
    require(len(names) == 89, "Check the number of declarations in Appendix B")
    for key, name in [("intro:lagrange", "lagrange"), ("outlook:cauchy", "exists_elementOrder_eq_prime")]:
        row = r"Corollary~\ref{" + key + r"} & \lean{Palomar.Loop." + name + "}"
        require(tex.count(row) == 1, f"Missing or duplicated corollary entry for {key}")
    table, checks = glossary(tex)
    target = "finite_simple_automorphic_loop_is_group"
    doc = f"""# From the preprint to Lean

Theorem 1.1 is {link("Solution.lean", target)}.
It uses {link("Palomar/Main.lean", "kinyon")}. Theorems 1.3 and 1.4 restate
Proposition 3.3 and Theorem 6.6. The [separate Lean proofs](CONSEQUENCES.md) of Corollaries 1.2 and 8.1
are `Palomar.Loop.lagrange` and `Palomar.Loop.exists_elementOrder_eq_prime`.

Each link opens a declaration or a field used in the proof. Some rows give
the ingredients of a written argument. See [Appendix B](Proof.pdf#page=32)
for differences in hypotheses, intermediate identities and conclusions.
For the two examples see [the separate Lean checks](EXAMPLES.md).

After `lake build Solution`, run `python3 scripts/check_index.py --lean`
from the project root to check the source links, resolve the names and
check the examples, the fixed subloop argument and both corollaries. To regenerate this file use `--write`.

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
    parser.add_argument("--lean", action="store_true", help="requires lake build Solution")
    args = parser.parse_args()
    doc, names, checks = index()
    if args.write:
        OUTPUT.write_text(doc, encoding="utf-8")
    require(OUTPUT.read_text(encoding="utf-8") == doc, "Stale declaration links. Use --write.")
    print("Source links checked for Theorem 1.1, all 45 results and the 12 glossary entries.")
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
        print("Checked the glossary, index, both examples, fixed subloop proof and both corollaries.")


if __name__ == "__main__":
    main()
