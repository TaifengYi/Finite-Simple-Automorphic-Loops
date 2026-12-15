#!/usr/bin/env python3
"""Check the article sources and optionally typeset them in a clean directory.

No Lean or GAP process is started here. Run check_audit.py to recompute the
numerical inputs, and verify.py to build the proof and inspect its axioms.
"""
from __future__ import annotations

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

DOCS = Path(__file__).resolve().parents[1] / "docs"
CLAIM = "Palomar.finite_simple_automorphic_loop_is_group"
PAPERS = ("Proof", "LocalDescent", "Errata")
DISCLOSURE = (
    "GPT 6.3 Astra had access to Visual Studio Code, Wolfram Alpha and Exa. "
    "GPT 6.3 Astra assisted substantially in Lean formalization, proof and manuscript "
    "writing. The author takes full responsibility for its contents."
)
BUILD = f"""lake build Solution
lake env lean --stdin <<'LEAN'
import Solution
#check {CLAIM}
#print axioms {CLAIM}
LEAN"""
CHECKS = """python3 scripts/verify.py --supplement
python3 scripts/check_statement.py
lake comparator --paranoid"""


def require(test: bool, text: str) -> None:
    if not test:
        raise SystemExit(text)


def rows(body: str) -> list[list[str]]:
    """Read one of the four simple numeric tables in Appendix D."""
    text = re.sub(r"[\s{}_$]|\\,|\\mathrm", "", body).replace("O'N", "ON")
    return [line.split("&") for line in text.split(r"\\") if line]


def check_appendix(tex: str) -> None:
    code = (DOCS / "audit/Automorphic_Loops_Certificates.g").read_text(encoding="utf-8")

    def data(name: str) -> list:
        # The four data lists in the GAP file also have JSON syntax.
        return json.loads(code.split("  " + name + " := ", 1)[1].split(";", 1)[0])

    body = tex.split(r"\label{tab:6}", 1)[1]
    table, powers, products, bounds = (
        rows(x) for x in re.findall(r"\\midrule(.*?)\\bottomrule", body, re.S)
    )
    inv = [[n, name.upper(), str(col), str(order), str(index), test.title()]
           for n, group in data("inventory") for col, name, order, index, test in group]
    require(len(table) == 18 and table == inv, "Table 6 and the GAP inventory disagree")
    require(len(powers) == 5 and powers == [list(map(str, r)) for r in data("powers")],
            "The power witnesses disagree")
    names = {(r[0], int(r[2])): r[1] for r in inv}
    expected = [[n, names[n, d], {2: "2A", 3: "2B"}[h], names[n, b1], names[n, b2],
                 str(x), str(y)] for n, d, h, b1, b2, (x, y) in data("products")]
    require(len(products) == 6 and products == expected, "The product witnesses disagree")
    require(len(bounds) == 2 and bounds == [[n, str(a), str(z)] for n, _, a, z in data("bounds")],
            "The character bounds disagree")
    print("All 18 rows and all 13 non-order tests agree with the GAP input.")


def check_sources(name: str, tex: str) -> list[str]:
    where = tex.find(r"\section*{Checking the Lean proof}")
    decl = tex.find(r"\textbf{AI declaration.}")
    require(0 < where < decl and tex.count("AI declaration.") == 1
            and DISCLOSURE in " ".join(tex[decl:].split()), f"{name} back matter changed")
    commands = re.findall(r"\\begin{verbatim}\n(.*?)\n\\end{verbatim}", tex, re.S)
    require(commands[-2:] == [BUILD, CHECKS], f"{name} check instructions changed")
    if name == "LocalDescent":
        for pattern, count in [(r"\\para{(\d+)}", 59), (r"\\label{thm:(\d+)}", 12),
                               (r"\\label{eq:(\d+)}", 5), (r"\\label{fig:(\d+)}", 3),
                               (r"\\label{tab:(\d+)}", 6), (r"\\label{sec:(\d+)}", 10),
                               (r"\\bibitem{r(\d+)}", 34)]:
            require(list(map(int, re.findall(pattern, tex))) == list(range(1, count + 1)),
                    f"Missing or misordered manuscript items matching {pattern}")
        check_appendix(tex)
    elif name == "Proof":
        tags = [l + str(n) for l, m in zip("RICEA", [4, 5, 9, 14, 7], strict=True)
                for n in range(1, m + 1)]
        require(re.findall(r"\\tag{([RICEA]\d+)}", tex) == tags, "Proof equation tags changed")
        for part in re.findall(r"\\lean{([A-Z][a-zA-Z0-9]*)}", tex):
            require((DOCS.parent / f"Palomar/{part}.lean").is_file(),
                    f"No principal module named {part}")
    print(f"{name}.tex source checks passed.")
    return commands


def extracted(text: str) -> str:
    return "\n".join(" ".join(line.split()) for line in text.splitlines() if line.strip())


def check_pdf(pdf: Path, commands: list[str]) -> None:
    text = subprocess.check_output(["pdftotext", "-layout", pdf, "-"]).decode()
    pages = text.rstrip("\f\n").split("\f")
    require("??" not in text and "\ufffd" not in text, f"Missing glyph or reference in {pdf.name}")
    require(text.count("AI declaration.") == 1 and "AI declaration." in pages[-1]
            and "Checking the Lean proof" in pages[-1] and DISCLOSURE in " ".join(pages[-1].split()),
            f"Check the declaration and instructions on the last page of {pdf.name}")
    for block in commands:
        require(extracted(block) in extracted(text), f"Unrecoverable code in {pdf.name}")
    print(f"{pdf.name} has {len(pages)} pages and {len(commands)} readable code blocks.")


def build(name: str, commands: list[str], output: Path | None) -> None:
    with tempfile.TemporaryDirectory(prefix="kinyon-paper-") as temp:
        cwd = Path(temp)
        tex = name + ".tex"
        shutil.copyfile(DOCS / tex, cwd / tex)
        env = dict(os.environ, SOURCE_DATE_EPOCH="1797336000", FORCE_SOURCE_DATE="1", TZ="UTC")
        for _ in range(3):
            result = subprocess.run(["pdflatex", "-no-shell-escape", "-interaction=nonstopmode",
                                     "-halt-on-error", tex], env=env, cwd=cwd,
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            log = result.stdout.decode(errors="replace")
            require(result.returncode == 0, log[-2000:])
        # TikZ loads epstopdf, but these documents use no PostScript graphics.
        expected = "Package epstopdf Warning: Shell escape feature is not enabled."
        flaws = [s for s in log.splitlines() if s != expected and any(w in s for w in
                 ("Warning:", "undefined references", "Overfull", "Missing character", "duplicate"))]
        require(not flaws, "\n".join(flaws))
        pdf = cwd / (name + ".pdf")
        check_pdf(pdf, commands)
        print("Rebuilt SHA-256", sha256(pdf.read_bytes()).hexdigest())
        if output is not None:
            with pdf.open("rb") as src, (output / pdf.name).open("xb") as dest:
                shutil.copyfileobj(src, dest)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", action="store_true", help="Use pdfLaTeX and pdftotext")
    parser.add_argument("--readback", action="store_true", help="Read the supplied PDFs with pdftotext")
    parser.add_argument("--output", type=Path, help="Keep rebuilt PDFs in a new directory")
    args = parser.parse_args()
    if args.output:
        require(args.build, "--output requires --build")
        args.output.mkdir(parents=True, exist_ok=False)
    for name in PAPERS:
        tex = (DOCS / (name + ".tex")).read_text(encoding="utf-8")
        commands = check_sources(name, tex)
        if args.readback:
            check_pdf(DOCS / (name + ".pdf"), commands)
        if args.build:
            build(name, commands, args.output)


if __name__ == "__main__":
    main()
