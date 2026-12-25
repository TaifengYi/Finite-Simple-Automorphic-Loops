#!/usr/bin/env python3
"""Check the article sources and optionally typeset them in a clean directory.

No Lean or GAP process is started here. Run check_audit.py to recompute the
numerical inputs, and verify.py to build the proof and inspect its axioms.
"""
from __future__ import annotations

import argparse
import gzip
from hashlib import sha256
from io import BytesIO
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tarfile
import tempfile

from verify import fingerprint, sources

DOCS = Path(__file__).resolve().parents[1] / "docs"
CLAIM = "Palomar.finite_simple_automorphic_loop_is_group"
PAPERS = ("Proof", "LocalDescent", "Errata")
COMPACT = "Proof-Compact"
PROJECT_URL = "https://github.com/TaifengYi/Finite-Simple-Automorphic-Loops"
PREPRINT_DISCLOSURE = (
    "The author used GPT 6.3 Astra in Codex extensively to develop the proof, formalize it "
    "in Lean 4, and draft and revise the manuscript. AI agents checked arguments and "
    "calculations. The model had access to Visual Studio Code, Wolfram Alpha and Exa. The "
    "author has verified the proof structure and the citations in the manuscript and takes "
    "full responsibility for the mathematics, code and text."
)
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
    if name == "Proof":
        decl = tex.find(r"\textbf{AI Declaration.}")
        require(0 < tex.find(r"\maketitle") < decl < tex.find(r"\section{Introduction}") < where
                and tex.count("AI Declaration") == 1
                and PREPRINT_DISCLOSURE in " ".join(tex[decl:].replace("~", " ").split()),
                "The preprint must disclose AI use between the abstract and introduction")
    else:
        decl = tex.find(r"\textbf{AI declaration.}")
        require(0 < where < decl and tex.count("AI declaration") == 1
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
        tags = [l + str(n) for l, m in zip("RICE", [4, 5, 9, 14], strict=True)
                for n in range(1, m + 1)]
        require(re.findall(r"\\label\{form:([^}]+)\}", tex) == tags,
                "Missing or misordered equation labels in Proof.tex")
        markers = [
            r"\label{intro:lagrange}", r"\label{intro:regular}", r"\label{intro:square}",
            r"\label{fig:proof}", r"\label{base:A5}", r"\label{base:dihedral}",
            r"\label{sec:odd}", r"\label{regular:odd}", r"\label{sec:tools}",
            r"\label{tools:baer}", r"\label{tools:paired}", r"\label{tools:group}",
            r"\label{sec:inner}",
            r"\label{tab:uses}", r"\label{tab:notation}",
            r"\label{inner:orbit-square}", r"\label{fig:dihedral}", r"\label{sec:square}",
            r"\label{fig:orbits}", r"\label{squares:transport}",
            r"\label{squares:shift}", r"\label{squares:odd}", r"\subsection{Where simplicity is needed}",
            r"\label{fig:exchange}", r"\label{squares:exchange}", r"\label{squares:group}",
            r"\label{squares:translations}", r"\label{sec:coprime}", r"\label{fig:A5}",
            r"\begin{proof}[Proof of Theorem~\ref{thm:main}]", r"\label{sec:outlook}", r"\label{outlook:cauchy}", r"\appendix",
            r"\label{sec:two}", r"\label{fig:line}",
            r"\label{two:kernel}", r"\label{two:exponent}",
            r"\label{sec:lean}", r"\subsection{Following the argument}",
            r"\subsection{Additional checks}", r"\begin{thebibliography}",
        ]
        positions = [tex.find(marker) for marker in markers]
        require(min(positions) >= 0 and positions == sorted(positions),
                "Check diagram, examples, tables, main proof and appendices")
        require(all(tex.count(k) == 1 for k in (
            r"\author{Yi Taifeng}", r"\begin{abstract}", r"\end{abstract}",
            r"\begin{theorem}[Kinyon's conjecture]\label{thm:main}",
            r"\begin{proof}[Proof of Theorem~\ref{thm:main}]",
            r"\lean{" + fingerprint(sources()) + "}",
        )), "Check preprint author, abstract, main theorem and Lean source digest")
        metadata = (DOCS / "arXiv-metadata.txt").read_text(encoding="utf-8")
        abstract = tex.split(r"\begin{abstract}")[1].split(r"\end{abstract}")[0]
        abstract = " ".join(abstract.split()).replace("~", " ").replace(
            r"\mathbb F_2", r"\mathbb{F}_2"
        )
        title = "Every finite simple automorphic loop is a group"
        require("{" + title + "}" in tex and metadata.startswith(
            f"Title\n{title}\n\nAuthors\nYi Taifeng\n\nAbstract\n{abstract}\n\n"
        ), "Inconsistent preprint metadata")
        results = re.findall(r"\\begin\{(theorem|lemma|proposition|corollary)\}", tex)
        # Theorems 1.3 and 1.4 repeat Proposition 3.3 and Theorem 6.6.
        require(len(results) == 50 and tex.count(r"\begin{proof}") == tex.count(r"\end{proof}") == 48,
                "Check the number of statements and proofs in the preprint")
        labels = re.findall(r"\\label\{([^}]+)\}", tex)
        targets = set(re.findall(r"\\(?:eqref|ref|pageref)\{([^}]+)\}", tex))
        require(len(set(labels)) == len(labels) and targets <= set(labels),
                "Duplicate or unresolved label in Proof.tex")
        items = re.findall(r"\\bibitem\{([^}]+)\}", tex)
        cited = {k for c in re.findall(r"\\cite(?:\[[^]]*\])?\{([^}]+)\}", tex)
                 for k in c.split(",")}
        require(len(items) == len(cited) == 19 and set(items) == cited,
                "Duplicate, uncited or missing bibliography item in Proof.tex")
        for part in re.findall(r"\\lean{([A-Z][a-zA-Z0-9]*)}", tex):
            require((DOCS.parent / (f"{part}.lean" if part == "Solution" else f"Palomar/{part}.lean")).is_file(),
                    f"No principal module named {part}")
    print(f"{name}.tex source checks passed.")
    return commands


def extracted(text: str) -> str:
    return "\n".join(" ".join(line.split()) for line in text.splitlines() if line.strip())


def check_pdf(pdf: Path, commands: list[str]) -> None:
    text = subprocess.check_output(["pdftotext", "-layout", pdf, "-"]).decode()
    pages = text.rstrip("\f\n").split("\f")
    require("??" not in text and "\ufffd" not in text, f"Missing glyph or reference in {pdf.name}")
    if pdf.stem in ("Proof", COMPACT):
        narrow = pdf.stem == COMPACT
        require(all(c in "\t\n\f\r" or ord(c) >= 32 for c in text),
                "Unmapped control characters in the preprint")
        require("python3 scripts/check_index.py --lean" in extracted(text).splitlines(),
                "Appendix B must reproduce the index command with two ASCII hyphens")
        require("Theorem 1.1" in pages[int(narrow)] and "Proof of Theorem 1.1" in text,
                f"Check Theorem 1.1 and its proof in {pdf.name}")
        if not narrow:
            require(f"{len(pages)} pages." in (DOCS / "arXiv-metadata.txt").read_text(encoding="utf-8"),
                    "Page count does not match the preprint metadata")
        require(text.count("AI Declaration.") == 1
                and 0 < pages[0].find("Abstract.") < pages[0].find("AI Declaration.")
                < pages[0].find("1. Introduction")
                and PREPRINT_DISCLOSURE in " ".join(pages[0].split()),
                f"Check the first-page AI Declaration in {pdf.name}")
        require("the fibre of" in " ".join(pages[1].split()) and "Counting fibres" in pages[1],
                "Corollary 1.2 must explain the count of fibres")
        require(not re.search(r"^[ \t]*[xX]\.[ \t]*$", text, re.M),
                f"Stranded variable in {pdf.name}")
        refs = text.split("[3] AxiomMath,", 1)[-1].split("[4] R. Baer", 1)[0]
        require(PROJECT_URL in pages[-1] and "[3] AxiomMath," in text and all(
            f"https://github.com/{org}/CFSG" in refs for org in ("AxiomMath", "Qiuzhen-CFSG")
        ), f"Check printed repository addresses in {pdf.name}")
        require(0 < text.find("Figure 1. Main dependencies") < text.find("Example 2.6.")
                < text.find("Example 2.7 (A nontrivial commutator on six points)")
                < text.find("Lemma 4.3 (") < text.find("Lemma 4.4 (") < text.find("Lemma 4.5 (")
                < text.find("Table 1. Where the hypotheses") < text.find("Table 2. Notation")
                < text.find("Figure 3. Apply") < text.find("Lemma 6.1 (Transport along an orbit). (a)")
                < text.find("(b) For xu", text.find("Lemma 6.1 (Transport along an orbit)")) < text.find("Lemma 6.2.")
                < text.find("Lemma 6.3. Let") < text.find("Where simplicity is needed.")
                < text.find("Proposition 6.4.") < text.find("Theorem 6.6.")
                < text.find("Proof of Theorem 1.1") < text.find("Corollary 8.1 (")
                < text.find("Appendix A. The case")
                < text.find("Appendix B. The formal proof") < text.find("Following the argument.")
                < text.find("Additional checks.") < text.find("Group theory inputs."),
                "Check the order of the preprint's main results and appendices")
        compact = " ".join(text.split())
        require("the inversion map J(x) = x" in " ".join(pages[1 + int(narrow)].split())
                and "smallest possible order of a nonassociative automorphic loop" in compact
                and "Lemma 6.3 fails without simplicity" in compact
                and "we keep x fixed but vary the rotation" in compact
                and "Lemma 6.1a" not in text and "Lemma 6.1b" not in text,
                "Check the introduction, minimum order, Lemma 6.1 and Sections 6 and 7")
        appendix = [p for p in pages if "Appendix B. The formal proof" in p]
        require(len(appendix) == 1 and all(t in appendix[0] for t in (
            "Palomar registry", "PALOMAR-2026-12-19-000073",
            "docs/DECLARATIONS.md", "docs/SECTION6.md", "docs/DIHEDRAL.md",
            "Group theory inputs.", "Supplement.lean", PROJECT_URL, "Additional checks."
        )), "Appendix B must fit on a single page with its repository links")
        require("Lean glossary." not in text and "Declarations for Sections 2" not in text,
                "The Lean tables belong in the repository")
    else:
        require(text.count("AI declaration.") == 1 and "AI declaration." in pages[-1]
                and DISCLOSURE in " ".join(pages[-1].split()),
                f"Check the declaration on the last page of {pdf.name}")
    require("Checking the Lean proof" in pages[-1],
            f"Check the instructions on the last page of {pdf.name}")
    for block in commands:
        require(extracted(block) in extracted(text), f"Unrecoverable code in {pdf.name}")
    print(f"{pdf.name} has {len(pages)} pages and {len(commands)} readable code blocks.")


def build(name: str, commands: list[str], output: Path | None) -> None:
    with tempfile.TemporaryDirectory(prefix="kinyon-paper-") as temp:
        cwd = Path(temp)
        tex = ("Proof" if name == COMPACT else name) + ".tex"
        inputs = (["-jobname=" + COMPACT, r"\def\CompactProof{1}\input{Proof.tex}"]
                  if name == COMPACT else [tex])
        shutil.copyfile(DOCS / tex, cwd / tex)
        env = dict(os.environ, SOURCE_DATE_EPOCH="1798113600" if name in ("Proof", COMPACT) else "1797336000", FORCE_SOURCE_DATE="1", TZ="UTC")
        for _ in range(3):
            result = subprocess.run(["pdflatex", "-no-shell-escape", "-interaction=nonstopmode",
                                     "-halt-on-error", *inputs], env=env, cwd=cwd,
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


def package_preprint(path: Path) -> None:
    """Prepare only the self-contained TeX source. No network access is needed."""
    require(path.name.endswith(".tar.gz"), "Use a .tar.gz filename for the preprint source")
    name = "Proof.tex"
    data = (DOCS / name).read_bytes()
    with path.open("xb") as output, gzip.GzipFile(
        filename="", fileobj=output, mode="wb", mtime=0
    ) as compressed, tarfile.open(
        fileobj=compressed, mode="w", format=tarfile.USTAR_FORMAT
    ) as archive:
        entry = tarfile.TarInfo(name)
        entry.size = len(data)
        entry.mtime = 1798113600
        archive.addfile(entry, BytesIO(data))
    with tarfile.open(path, "r:gz") as archive:
        require(archive.getnames() == [name], "Unexpected file in preprint archive")
        source = archive.extractfile(name)
        require(source is not None and source.read() == data, "Preprint archive differs from source")
    print(f"Wrote {path} containing {name} only.")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", action="store_true", help="Use pdfLaTeX and pdftotext")
    parser.add_argument("--readback", action="store_true", help="Read the supplied PDFs with pdftotext")
    parser.add_argument("--output", type=Path, help="Keep rebuilt PDFs in a new directory")
    parser.add_argument("--arxiv-source", type=Path, metavar="FILE.tar.gz",
                        help="Create a local source archive containing only Proof.tex")
    args = parser.parse_args()
    if args.output:
        require(args.build, "--output requires --build")
        args.output.mkdir(parents=True, exist_ok=False)
    for name in PAPERS:
        tex = (DOCS / (name + ".tex")).read_text(encoding="utf-8")
        commands = check_sources(name, tex)
        layouts = (name, COMPACT) if name == "Proof" else (name,)
        for layout in layouts:
            if args.readback:
                check_pdf(DOCS / (layout + ".pdf"), commands)
            if args.build:
                build(layout, commands, args.output)
    if args.arxiv_source:
        package_preprint(args.arxiv_source)


if __name__ == "__main__":
    main()
