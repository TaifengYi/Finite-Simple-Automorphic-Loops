# Finite group results

The Lean sources in this directory are the part of [AxiomMath/CFSG](https://github.com/AxiomMath/CFSG/tree/b74053fde8c09f763d5537cedc5270ef8a8676b0) used for the following three results and the modules they import. The upstream checkout used Lean 4.36.0. Each proof is compiled from source in this project.

| Result | Lean declaration | Used for |
| --- | --- | --- |
| [Baer–Suzuki](CFSG/GroupTheory/BaerSuzuki.lean) | `CFSG.BaerSuzuki.baer_suzuki_iff` | An odd-order rotation inverted by an involution in the inner mapping group |
| [Glauberman's Z* theorem](CFSG/LocalAnalysis/ZStar.lean) | `CFSG.ZStar.glauberman_zStar` | An odd normal subgroup containing the commutators with inversion |
| [Feit–Thompson](CFSG/FeitThompson/OddOrderTheorem.lean) | `CFSG.FeitThompson.isSolvable_of_odd_natCard` | Solvability of an odd-order subgroup of the multiplication group |

The Z* proof uses part of AxiomMath's port of [Qiuzhen-CFSG/CFSG](https://github.com/Qiuzhen-CFSG/CFSG/tree/96b2a02085dc678f3e0a97b334c31ada599c55fd) by Tianjiao Nie and contributors. The [upstream third-party inventory](CFSG/ThirdParty/README.md) is reproduced for attribution. It describes the full upstream distribution. Only its QiuzhenCFSG directory is present here. The odd-order theorem applied in the loop proof is AxiomMath's own proof under `CFSG/FeitThompson`.

The classification theorem, its catalogue of families and the Tau Ceti classification statement are outside this dependency graph. No verification of the full upstream repository is claimed.

## Port to Lean 4.37

- Files correspond by path after stripping the leading `vendor/` prefix. The [AxiomMath license](LICENSE), [Qiuzhen license](CFSG/ThirdParty/QiuzhenCFSG/LICENSE), upstream attribution and existing notices are retained.
- A comment at the beginning of each changed Lean file identifies the port or split. Changes narrow large import sets, add the particular imports needed on the pinned Mathlib revision, or adapt proofs to Lean and Mathlib changes. Examples include the orientation of `Finsupp.single_apply`, permutation support as a finset, matrix rank, and basis constructions.
- [FeitThompsonImports.lean](CFSG/FeitThompsonImports.lean) is an added collection of specific Mathlib imports. It supplies no declarations.
- The large Qiuzhen module [PFsection3_5.lean](CFSG/ThirdParty/QiuzhenCFSG/FeitThompson/PFsection3/PFsection3_5.lean) was divided at a declaration boundary. It imports [PFsection3_5First.lean](CFSG/ThirdParty/QiuzhenCFSG/FeitThompson/PFsection3/PFsection3_5First.lean) to respect the per-file limit. Both are compiled.
- The exact upstream revision is recorded in [formalization.yaml](../formalization.yaml). [The source inventory](../scripts/vendor_inventory.py) can compare every vendored Lean file to a local checkout of that revision without writing to it.

The project uses Apache-2.0. The human author and responsible maintainer of the loop formalization is Yi Taifeng. The vendored work is credited separately as above.
