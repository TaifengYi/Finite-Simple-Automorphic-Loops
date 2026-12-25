# Verification of Kinyon's conjecture

**Palomar version 2.** On 24 December 2026, Palomar registered [PALOMAR-2026-12-19-000073 v2](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000073&version=2) at [commit `a3d887468a20c3aa04099a6d29ad50b4f922056a`](https://github.com/TaifengYi/Finite-Simple-Automorphic-Loops/tree/a3d887468a20c3aa04099a6d29ad50b4f922056a). The Lean proof passed [mechanical verification](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/51615924575). The [automated editorial review](https://data.palomar-registry.org/evidence/PALOMAR-2026-12-19-000073-v2/e7f2e912bb56efd415a9b35162b10ab21d0194b23d12126adafbbd5ac14cbaba/review.json) identified no blocking problem.

**Palomar version 1.** For [version 1 of PALOMAR-2026-12-19-000073](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000073&version=1) at commit [`04cc39b12feba760a6bea477c0d56be02c996aca`](https://github.com/TaifengYi/Finite-Simple-Automorphic-Loops/commit/04cc39b12feba760a6bea477c0d56be02c996aca), the Lean proof passed mechanical verification. The automated editorial review identified no blocking problem. Palomar registered the entry on 19 December 2026.

**Zenodo version 3.0.** The DOI for the revised preprint and source archive is [10.5281/zenodo.25629085](https://doi.org/10.5281/zenodo.25629085). The 34-page PDF matches `docs/Proof.pdf` in the ZIP. The ZIP uses the `palomar` branch with Lean 4.37.0-rc2. Its top-level directory ends in the first 12 characters of the Git commit. All 1,866 Lean files and the pinned toolchain are unchanged from Zenodo version 2.0. The Palomar registration remains at version 2.

**Zenodo version 2.0.** The [preprint and source archive](https://doi.org/10.5281/zenodo.25611646) include the 34-page paper and a ZIP of [commit `00114d0ff7ed`](https://github.com/TaifengYi/Finite-Simple-Automorphic-Loops/tree/00114d0ff7edfe0fd907f3355f96a7933f5a0270). The [changes since the registered commit](https://github.com/TaifengYi/Finite-Simple-Automorphic-Loops/compare/a3d887468a20c3aa04099a6d29ad50b4f922056a...00114d0ff7edfe0fd907f3355f96a7933f5a0270) cover the exposition, layout, documentation, metadata and paper checks. All Lean sources and the pinned toolchain are identical in the two snapshots.

The declaration is `Palomar.finite_simple_automorphic_loop_is_group`. It takes a finite loop, assumes automorphicity and simplicity, and gives a group on the same type with the same multiplication and identity. It covers all finite orders, including one.

## Local verification

On 15 December 2026, both builds of [Solution](../Solution.lean) passed local statement comparison, the axiom check and all six checks in `lake comparator --paranoid`.

| Source branch | Lean | Comparator JSON | Build, axiom and statement checks |
| --- | --- | --- | --- |
| `main` | [4.37.0](https://github.com/leanprover/lean4/releases/tag/v4.37.0) | [Accepted](verification/lean-4.37.0.json) | [Selected output](verification/axioms-4.37.0.txt) |
| `palomar` | [4.37.0-rc2](https://github.com/leanprover/lean4/releases/tag/v4.37.0-rc2) | [Accepted](verification/lean-4.37.0-rc2.json) | [Selected output](verification/axioms-4.37.0-rc2.txt) |

Both branches use the same Lean proof sources and [Mathlib revision](https://github.com/leanprover-community/mathlib4/tree/6111d4cc08ee82f5ff37ea57ea1340cbbdfad446). The `palomar` branch uses the [compiler pinned by Mathlib](https://github.com/leanprover-community/mathlib4/blob/6111d4cc08ee82f5ff37ea57ea1340cbbdfad446/lean-toolchain). The two builds used separate build directories. To reproduce either registered proof, check out the corresponding Palomar commit linked above and use its pinned toolchain.

## What to check first

1. Read the assumptions in [Challenge.lean](../Challenge.lean). Its only imports are three Mathlib modules. In particular, it does not assume the existence of a group structure on the loop. Each division is the inverse of a translation.
2. Read [Solution.lean](../Solution.lean). Its theorem has the same name and type. The two files are built separately. A single `sorry` in the comparison problem stands for the proof to be checked. No admitted result occurs in the proof's transitive dependencies.
3. Check the meaning of simplicity in [Simplicity.lean](../Palomar/Simplicity.lean) and the assembly in [Main.lean](../Palomar/Main.lean). The group theorems used there are proved from source. The [proof article](Proof.pdf) and [module guide](PROOF.md) explain the argument.
4. Check the three permitted axioms in [comparator.json](../comparator.json). Lean reports exactly `propext`, `Classical.choice` and `Quot.sound` for the main result. The same list suffices for every checked supplementary declaration.

The formalization uses the Baer–Suzuki theorem, Glauberman's Z* theorem and the Feit–Thompson theorem. See [source provenance](../vendor/PROVENANCE.md) for the ports of these results. Neither the classification theorem nor the numerical tests from the [revised local descent article](LocalDescent.pdf) are inputs to this proof. The [manuscript audit](MANUSCRIPT.md) identifies the parts of the second argument that have separate Lean proofs.

## Build and check from source

Use a fresh checkout, Git, Elan and Python 3.11 or later. Run commands from the project root. Python scripts use the standard library. Internet access is needed to obtain the toolchain and the exact dependencies from the manifest. Retain the checked-in manifest. Use separate directories for the two toolchains.

For a quick check of the source tree and recorded evidence, without installing Lean, run

```sh
python3 scripts/verify.py --source-only
python3 scripts/check_records.py
```

The second command compares the current build inputs with the selected transcript and checks the recorded judgements and axiom lists. It cannot authenticate a report. To generate new evidence, build the project.

```sh
lake build Solution
lake env lean --stdin <<'LEAN'
import Solution
#check Palomar.finite_simple_automorphic_loop_is_group
#print axioms Palomar.finite_simple_automorphic_loop_is_group
LEAN
```

To build the independent statement, the proof and the supplementary library, run

```sh
python3 scripts/verify.py --supplement
python3 scripts/check_statement.py
```

On `palomar` use `python3 scripts/verify.py --registry --supplement` to enforce equality with Mathlib's toolchain. This flag performs a local version check. On `main` a version difference is expected. The relevant Mathlib modules were built from source on `main`. For a limited-memory host, `export LEAN_NUM_THREADS=2` bounds Lean's worker pool. If a Mathlib update hook attempts to download an incompatible cache, set `MATHLIB_NO_CACHE_ON_UPDATE=1` before building. With the matching compiler a Mathlib cache can speed up the first build. Allow ample disk space for the compiler and dependencies. The release checkout here used about 9.3 GiB in `.lake` in addition to the toolchain.

The [verification script](../scripts/verify.py) checks the nine dependency revisions and their tracked files. It reads module headers with Lean, traces the imports of both libraries and invokes `#print axioms` on 10 main declarations including the three group inputs, then on 33 supplementary declarations. The excerpts above retain the build status, versions, fingerprints, axiom lines and isolation tests. They omit paths, timings, warnings and progress output. The raw Comparator reports include build warnings. The ported group library has deprecation and linter warnings. The only warning about an admitted statement belongs to `Challenge`.

The [isolation script](../scripts/check_statement.py) removes the project directories from the Lean search path and checks that importing `Solution`, `Palomar.Basic` and `Challenge` fails. It compiles a separate copy of the statement using only the dependencies and toolchain. Its export matched the project's statement export byte for byte in both builds. A further compilation with an unpredictable module name differed only in three module-name fields. No rewriting is used for Comparator.

## Statement comparison and kernel replay

On a Linux system with Bubblewrap and usable unprivileged user namespaces, run

```sh
lake comparator --paranoid --json > comparison.json
```

The command needs space for the uncompressed proof export in the temporary directory. The supplied reports have `sandboxed` set to `true` and `judgement` set to `accepted`. Under `report`, inspect `compare_statements`, `check_axioms` and each value of `kernel_reports`. They each say `success`. This host lacked `/run/user`, so a local Bubblewrap wrapper mounted an additional empty temporary filesystem at `/run` before Lake's mount at `/run/user`. All other sandbox arguments were retained.

| Check | Full proof | Even case | Supplement |
| --- | --- | --- | --- |
| Lean default | accepted | accepted | accepted |
| Lean paranoid | accepted | accepted | accepted |
| lean4lean | 109,653 | 17,782 | 62,441 |
| NanoDa | accepted | accepted | accepted |
| con-ron | 109,656 | 17,785 | 62,444 |
| con-leche | 109,656 | 17,785 | 62,444 |

Numbers are declaration counts printed by the respective successful checkers. The first two rows are configurations of the Lean kernel. The six checks should not be counted as six independent kernel implementations. The full-proof counts agree between compilers. The last two columns come from additional Lean 4.37.0 replays.

The [even case](verification/even-order.json) and [supplement](verification/supplement.json) were run with `lake check` on explicit exports. That command checks axiom use and kernel acceptance. Only the full proof has a separate statement for Comparator. Reproduce these extra checks after building with `--supplement` on `main`.

```sh
python3 scripts/export_proof.py Palomar.Even even.ndjson
lake check --from-export even.ndjson --paranoid --json > even.json
python3 scripts/export_proof.py Supplement supplement.ndjson
lake check --from-export supplement.ndjson --paranoid --json > supplement.json
```

The first export targets `Palomar.Loop.associative_of_even`. The second targets the list `SUPPLEMENTARY` in [verify.py](../scripts/verify.py). The [export script](../scripts/export_proof.py) follows the target order in [Lake's checker](https://github.com/leanprover/lean4/blob/v4.37.0/src/lean/lake/Lake/CLI/Check.lean) and writes only to new files.

## Replay without a project checkout

A [separate replay](verification/archive.json) used the exported Lean 4.37.0 statement and proof. The archive needs the official toolchain, Python and the same sandbox support. It needs no Mathlib checkout or project build. The comparison checks the exported statements, the allowed axioms and the proof data. A source build is the way to check the correspondence between that data and the source files.

To recreate the two exports from the built `main` branch and check them in a separate directory, run

```sh
mkdir ../kinyon-replay
cp comparator.json lean-toolchain scripts/replay.py ../kinyon-replay/
python3 scripts/export_proof.py Challenge ../kinyon-replay/Challenge.ndjson.xz
python3 scripts/export_proof.py Solution ../kinyon-replay/Solution.ndjson.xz
cd ../kinyon-replay
python3 replay.py --report comparison.json
```

The [replay script](../scripts/replay.py) checks the uncompressed sizes and SHA-256 digests, then invokes `lake comparator --challenge-from-export … --solution-from-export … --paranoid --json`. In this mode dependency resolution, builds and exports are marked `skipped` because both inputs already exist. The statement comparison, axiom check and all kernel runs still take place. Use `--lean-only` for a shorter replay with Lean's default kernel. The script refuses to overwrite a report. Set `TMPDIR` to a location with at least 1.3 GB available for decompression.

## Fingerprints

There are 1,866 local Lean files. The proof import closure contains 1,759 of them, including all 1,692 vendored group modules. The supplement adds 106 and the independent statement accounts for the last file. The source fingerprint is SHA-256 of UTF-8 lines of the form `<file SHA-256>  <relative path>` with a final LF, sorted by the path components as in `scripts/verify.py`. Build fingerprints also include `lean-toolchain`, `lakefile.toml`, `lake-manifest.json` and `comparator.json`.

| Source set | SHA-256 |
| --- | --- |
| All Lean files | `8dc5d4280a6dd4d7086255f6d01d8de0684abb41c18a7313165dd4aa62f3a325` |
| Solution import closure | `44df492e7c448dab0209a91183c772c82b9b44a3143fef3ff3bbf740f69fd2cd` |
| All Lean files and build inputs, 4.37.0 | `bf2a57fc4cffaf5fab6ccf59e48d285696c57aee5294bafbd0966edafac369f8` |
| All Lean files and build inputs, 4.37.0-rc2 | `a9623d860ab3b114e9632aee97d78bd1c4d8ec2fab5111dc331b874fcf22a87d` |

The release archives used here matched GitHub's release asset digests. These are the Linux x86-64 `.tar.zst` files.

| Compiler | Git commit | SHA-256 of archive |
| --- | --- | --- |
| 4.37.0 | `8ace68f13a4e75a6379035dc8cb6366221ca8c1d` | `7b808df6098591a7f3ce1d473e7a6d55043683fc9fb35242db744ce871f25a43` |
| 4.37.0-rc2 | `97c12b4b3a30da846df0acb6ea9bedffa21428ea` | `21f6c1950765a2fcfd34d9925904fe0032f85ca0601df147037b38b3fe0a1ce6` |

These hashes describe uncompressed NDJSON exports. Each file includes a header with the Lean version and commit.

| Export | Bytes | SHA-256 |
| --- | ---: | --- |
| Challenge 4.37.0 | 2,506,058 | `cbffc5e2056da08d42108639f9cf3faefeac8a2f1bbe6d57d77b411a4480909d` |
| Solution 4.37.0 | 1,239,694,237 | `166588b1c981ffc5c6ed58e580dd859f98713dd5cad73457cbd7c62a9453e81f` |
| Challenge 4.37.0-rc2 | 2,506,062 | `e81101178f6fc34d529dfc1ab4c67c1e28e9f8bfec81bcb1555f236659b5e0ae` |
| Solution 4.37.0-rc2 | 1,239,694,241 | `aa7f068b2e4d0047878ac7c74ae670a1624695767e74b394f6b9053dc16e32a4` |
| Even case 4.37.0 | 96,345,344 | `7a6442a1703cf97dadf6977082eb4709445d0db7d2caa1506d3bc079629f1244` |
| Supplement 4.37.0 | 467,997,375 | `5241e376508276e2ab7f98c9afe05d5a34df67da1865834182a5fb656be3791b` |

The two compilers agree down to the exported proof data. Substituting the 4.37.0-rc2 version and Git revision in the first line of each 4.37.0 export reproduced the recorded 4.37.0-rc2 digest for both Challenge and Solution. This was a separate comparison of hashes. Every kernel received its own compiler's original export. To compare builds directly, export both modules without compression and hash the contents after line one with `tail -n +2 Solution.ndjson | sha256sum` and similarly for Challenge. The Solution digest without the header is `ac2f11c0d9f79479bd9daab49eb6104829e9480a56188c068b59758e552b3591`. The Challenge digest without the header is `2645fb898a1ce131c60ad233550875c2addce9124c09353a7f0ebf13236d60ca`.

To compare the finite group sources with an existing AxiomMath/CFSG checkout containing [the pinned commit](https://github.com/AxiomMath/CFSG/tree/b74053fde8c09f763d5537cedc5270ef8a8676b0), run `python3 scripts/vendor_inventory.py /path/to/CFSG`. The inventory found 1,408 files unchanged, 282 adapted and two added. It also matched both licenses and the upstream third-party inventory.

## Checking the paper against Lean

After building `Solution`, run `python3 scripts/check_index.py --lean` from the project root.
The script compares the labels in [Proof.tex](Proof.tex) with [declarations.json](declarations.json),
locates the source lines and checks the [generated glossary and index](DECLARATIONS.md).
It checks 12 glossary expressions, 93 distinct declarations across 45 numbered results and
the two main entry points. It then checks the separate proofs for
[the dihedral examples](DIHEDRAL.md), [Section 6](SECTION6.md),
[the other examples and fixed subloop argument](EXAMPLES.md) and
[the two corollaries](CONSEQUENCES.md).
The permitted axioms are `propext`,
`Classical.choice` and `Quot.sound`. The independent blocks live outside the library
imported by `Solution`, and are checked separately from Comparator.

Without options the script only checks sources, links and table coverage. Use `--write` to
regenerate the index. To verify the new proofs without rebuilding the odd-order
theorems, see [the shorter build and `--section6` command](SECTION6.md).
The [index notes](DECLARATIONS.md#reading-the-proofs) describe differences in how the
proofs are organized. Resolving names alone cannot establish equivalence of a prose
argument and a formal statement.

### Checks on the revised preprint

On 24 December 2026, a fresh build of `Solution` used Lean 4.37.0-rc2
and local copies of the pinned dependency sources. This is the compiler
specified by the Mathlib revision above. The independent statement passed
`scripts/check_statement.py`. The SHA-256 digests of the new `Challenge` and
`Solution` exports matched the recorded 4.37.0-rc2 digests above. The earlier
Comparator runs remain the evidence for kernel replay.

The full `scripts/check_index.py --lean` run checked 133 axiom reports.
These covered the 93 indexed declarations, the two main entry points, 18
checks for the dihedral construction, 10 for the statements in Section 6,
seven for the other examples and fixed subloop argument, and three for
the two corollaries. All were within the permitted axiom set. The dihedral
checks include the minimum possible order and the identification of the
six-element example with the multiplication table in Vojtěchovský’s survey.

The expanded proof of Corollary 1.2 counts the fibres of the quotient map
and its restriction to the subloop. In [CONSEQUENCES.md](CONSEQUENCES.md),
`Hom.card_eq_mul_kernel` uses the same bijection by left translation.
The proof of `card_dvd_of_embedding` applies the count twice, then combines
the induction hypotheses. The corollary is `Palomar.Loop.lagrange`.

The paper records the Lean source digest. The two PDFs below use one LaTeX
source. The standard layout has 34 pages and the compact layout has 44.
A clean three-pass build reproduced each PDF byte for byte in the same
TeX environment.

| File | SHA-256 |
| --- | --- |
| [Proof.tex](Proof.tex) | `2cfc87f5d92d438d0a9121ea4b90a7f4bffd5f55714adb8296b01bf86e1e0b4b` |
| [Proof.pdf](Proof.pdf) | `f47133e1bfe74dee1a3d9b3590c8cf0d902297dc22759560544db8377682754f` |
| [Proof-Compact.pdf](Proof-Compact.pdf) | `5e84e03ea9956a61b31bbff67b7562e8f944b5956ded2778a353abbcf23842fb` |
| [CONSEQUENCES.md](CONSEQUENCES.md) | `a54c12355bdd84cae32635b4eb3fecce44e0c7e961123745f03239519640d0f5` |
| [DIHEDRAL.md](DIHEDRAL.md) | `ed7f77401ccd3c995741c87c073cbad44c7b4c4e70d80e8c4b88757e125a249f` |
| [SECTION6.md](SECTION6.md) | `6520cab6087bcf410589167f2bb4ca570932076029c8747ff138e06cd6f59f6a` |

## Papers and numerical checks

The [main preprint](Proof.pdf) has a single self-contained [LaTeX source](Proof.tex). The earlier [local descent manuscript](LocalDescent.tex) and the [correction note](Errata.tex) are retained for reference. From the repository root run

```sh
python3 scripts/check_papers.py --readback --build
python3 scripts/check_audit.py
```

To make an archive with only `Proof.tex`, add `--arxiv-source Kinyon-arXiv-source.tar.gz` to the first command. Choose a path that does not already exist. This is a local packaging step. The bibliography is part of the source and no BibTeX run is required. The [suggested arXiv metadata](arXiv-metadata.txt) is separate. The paper checker compares its title, author and abstract with the TeX file, and its page count with the PDF when PDF checks are enabled. To compile just the preprint, copy `docs/Proof.tex` to an empty directory and run `pdflatex -no-shell-escape -halt-on-error Proof.tex` three times there.

- The [paper check](../scripts/check_papers.py) checks the main preprint's numbering, references, statement and proof counts, bibliography and source digest. It also checks that the proof diagram, both examples and the tables of hypotheses and notation precede Theorem 6.6 and that the proof of Theorem 1.1 closes before the two appendices. It checks the earlier manuscript's numbered items and compares its table data with the GAP inputs. With `--readback` it reads the supplied PDFs with Poppler's `pdftotext`. With `--build` it runs pdfLaTeX three times per paper in a temporary directory with shell escape disabled, checks references, formatting warnings and code extraction, and checks the placement of the declaration and instructions. In both layouts of the preprint, the AI Declaration follows the abstract on page 1, Appendix B occupies one page and the final page contains the Lean commands. The check also verifies that the project address and the two repository addresses in reference [3] are visible in print. The two earlier documents retain their original placement of the declaration. Add `--output new-directory` to keep the PDFs. The local run used TeX Live 2025 with amsart, Latin Modern, mathtools, booktabs, microtype, upquote, TikZ, float and the other packages in the preambles, including mathpazo and titlesec for the earlier documents, and Poppler 25.03.0. Font and package versions can change the PDF bytes.
- The [audit script](../scripts/check_audit.py) replays four GAP scripts and two Python calculations. GAP 4.14.0 with CTblLib 1.3.11 reproduced all six stored transcripts together with Python. Use `GAP=/path/to/gap` to select a specific GAP executable. The [reconstructed companion](audit/Automorphic_Loops_Certificates.g) covers all 18 rows of Table 6 and all 13 non-order witnesses. The table inputs, computational evidence and [correction record](audit/REVISION.md) can be read separately. These replays do not check every argument or reference in the paper.

## Palomar verification and review

The metadata passed the v0.4 schema check. Local tests used the [Palomar verification sources](https://github.com/PalomarRegistry/PalomarSubmission/tree/e54accd4d2753bddebc7a485cad6f6ca73ec6df5) to check provenance, the license, the Comparator configuration, module headers, line counts and the matching compiler on `palomar`. The Git tree also passed the checks for submodules, LFS pointers and committed build artifacts. No dependency shadowed the top-level module names.

For version 2, Comparator checked `Palomar.finite_simple_automorphic_loop_is_group` against the [pinned statement](https://github.com/TaifengYi/Finite-Simple-Automorphic-Loops/blob/a3d887468a20c3aa04099a6d29ad50b4f922056a/Challenge.lean) using Lean 4.37.0-rc2. The [mechanical report](https://data.palomar-registry.org/evidence/PALOMAR-2026-12-19-000073-v2/e7f2e912bb56efd415a9b35162b10ab21d0194b23d12126adafbbd5ac14cbaba/mechanical-report.json) records the checks by Lean’s kernel, con-ron and nanoda. Palomar also [preserves the source](https://github.com/PalomarArchive/TaifengYi--Finite-Simple-Automorphic-Loops--23ce1638989c/tree/a3d887468a20c3aa04099a6d29ad50b4f922056a).

The version 1 proof used Lean 4.37.0-rc2 and passed [mechanical verification](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/49759272727) on 16 December 2026. The [public record](https://data.palomar-registry.org/entries/PALOMAR-2026-12-19-000073-v1.json) reports an automated editorial review outcome of `neutral` with no warnings, a registration status of `registered` and a trust level of `high`.

Each registration covers the Lean theorem at its pinned commit. The automated review assesses how the formal statement matches the mathematical claim. It does not establish novelty or constitute human peer review of the manuscript.
