# g34-lean: a Lean 4 formalization of the G34 paper

Contact: Benjamin Severn, benzsevern@gmail.com

**Status: pre-release.** The full build from source, the axiom check and the independent kernel replay of these
files are being run in public, on GitHub Actions in this repository, and have not finished. Version 1.0 will be
tagged and archived after all three pass.

This repository contains a Lean 4 formalization of the main results of

> Benjamin Severn, *Weil classes on abelian sixfolds and eightfolds of Weil type for Q(√−3)* (G34), version 1.5, Zenodo, doi:[10.5281/zenodo.23567073](https://doi.org/10.5281/zenodo.23567073).

**Paper version.** The Lean sources cite the paper by the line numbers of v1.5. Version 1.7, in preparation,
adds the account of this formalization. No theorem, lemma, proposition,
corollary or definition statement changed between v1.5 and v1.7. The differences and the line-number mapping are in
[docs/correspondence/printed/VERSIONS.md](docs/correspondence/printed/VERSIONS.md).

It is a self-contained snapshot, cut from commit `81d95349f1` of the author's development repository. It
contains exactly the import closure of the final statements (22,174 modules under `HodgeLean/`), the
pinned dependencies, and the build and replay tooling. Comments were edited for this release, to remove
references to internal working notes; the code outside comments is the same as at that commit. The build
and the kernel replay below are being run on the files published here.

## The final statements

Files are under `HodgeLean/Papers/G34/`; names are relative to the namespace `HodgeLean.Papers.G34`.

| Paper | Lean | File |
|---|---|---|
| Theorem A | `G34TheoremA.g34_theoremA` | `Assembly/G34TheoremA.lean` |
| Theorem B | `G34TheoremB.g34_theoremB` | `Assembly/G34TheoremB.lean` |
| Theorem C | `G34TheoremC.g34_theoremC_group` | `Assembly/G34TheoremCGroup.lean` |
| Theorem C, with the Hodge-group condition stated on Lie algebras | `G34TheoremC.g34_theoremC` | `Assembly/G34TheoremC.lean` |
| Corollary on abelian sixfolds of type III (`cor:typeIII`) | `g34_cor_typeIII` | `TypeIIICorollary.lean` |
| A type III sixfold with the generic Hodge group exists (not a numbered statement of the paper) | `typeIII_generic_member_exists` | `TypeIIIGenericMember.lean` |

Each statement is expected to depend only on the three standard axioms `propext`, `Classical.choice` and
`Quot.sound`; `scripts/check-axioms.sh` checks this at the end of the build, which has not finished yet. The closure declares no axioms, uses
neither the `sorry` nor the `admit` tactic, and does not use `native_decide`, `implemented_by` or `extern`.
(The English word "admit" occurs in comments.)

## What is claimed, and what is not

- **Claimed:** the Lean statements above are proved from Lean core, Mathlib and the HodgeConjecture
  library included here, with only the three standard axioms. No cited theorem is left as a hypothesis.
  [docs/correspondence/correspondence.md](docs/correspondence/correspondence.md) compares each statement,
  clause by clause, with the printed one and records every difference.
- **Modelling convention.** The corollary is stated for one sixfold at a time. The family and its moduli
  space are not constructed. The generic Hodge group of the family is represented by the identity
  component of the group of D-linear isometries of the polarization.
- **Not claimed:** the Hodge conjecture in general, or any statement beyond those listed. In particular
  the paper's remark that Theorem C applies outside a countable union of proper closed subvarieties of
  the moduli space is not formalized.

### Source notes in comments

Many comments name a printed source for a statement. "Checked against source" means the citation was
compared with the text. "Citation not checked against the text" means it was not, so its theorem number or
wording may be wrong. A citation with neither note has no recorded check. These notes concern attribution
only: the proofs are checked by Lean and do not rely on the citations.

## Building

Requirements: [elan](https://github.com/leanprover/elan). The toolchain (`leanprover/lean4:v4.36.0`) and
all dependencies are pinned (`lean-toolchain`, `lake-manifest.json`; Mathlib v4.36.0, `fc4f59e577`). The
HodgeConjecture library (upstream commit `2ead713179`) is included in the source tree.

```
scripts/build.sh
```

This deletes `.lake`, downloads Mathlib's official build cache (Mathlib only; every HodgeLean and
HodgeConjecture module is compiled locally), runs `lake build`, and prints the axiom report.

The largest modules need about 17 GB of memory to compile.

`.github/workflows/full-build.yml` does the same on GitHub-hosted runners, in stages that pass the compiled files
from one job to the next. It has not finished yet; the build time will be recorded here.

## Kernel replay

`tools/ReplaySet.lean` re-checks declarations in the Lean kernel, following `leanchecker`'s replay.
`.github/workflows/replay.yml` runs it on the compiled files of a finished full build, in the shards listed in
`tools/replay/shards.txt`.

* Replayed: every declaration of every `HodgeLean`, `HodgeConjecture` and `Other` module.
* Taken as given: Lean core, Mathlib and the other packages pinned in `lake-manifest.json` (the list is at the top
  of `tools/ReplaySet.lean`), and, while one module is replayed, the compiled modules it imports. Those of this
  repository are themselves replayed, in the same shard or another one.
* Skipped, as in `leanchecker`: `unsafe` and `partial` definitions. Each one is named in the log with its reason.
* `tools/replay/check_coverage.py` reads all logs and fails unless every module, and every declaration in it, is
  accounted for exactly once, from the same build archive.
* `tools/replay/control.sh` is the negative control: with one proof replaced, the kernel must refuse the set.

The replay starts from the output of the full build. Its result will be recorded here.

## Licence

Apache License 2.0; see `LICENSE` and `NOTICE`. Ported trees keep their own licence files and headers.

## Citation

If you use this formalization, cite the paper above and this repository (machine-readable metadata in
`CITATION.cff`):

> Benjamin Severn, *g34-lean: a Lean 4 formalization of the G34 paper*, pre-release, 2026.
> https://github.com/benzsevern/g34-lean. Contact: Benjamin Severn, benzsevern@gmail.com.
