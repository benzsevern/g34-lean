# g34-lean: a Lean 4 formalization of the G34 paper

Contact: Benjamin Severn, benzsevern@gmail.com

**Version 1.0** (29 December 2026), archived on Zenodo: doi:[10.5281/zenodo.25755864](https://doi.org/10.5281/zenodo.25755864).
The full build from source, with the axiom check at its end, and the kernel replay both passed on GitHub Actions in this
repository at commit `3cf0b86c5d` (full build run 51870368204; kernel replay run 51874570428). The v1.0 commit changes only
this README and `CITATION.cff`.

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
and the kernel replay below were run on the files published here.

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

Each statement depends only on the three standard axioms `propext`, `Classical.choice` and
`Quot.sound`; `scripts/check-axioms.sh` checked this at the end of the build. The closure declares no axioms, uses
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
from one job to the next. It finished on 24 December 2026 (run 51622867116), and again on the release sources on 26 December 2026 (run 51870368204).

## Kernel replay

`tools/ReplayView.lean` sends declarations to the Lean kernel again, following `leanchecker`'s replay.
`.github/workflows/replay.yml` runs it on the compiled files of a finished full build, in the shards listed in
`tools/replay/shards.txt`.

* Sent to the kernel again: the constants of every `HodgeLean`, `HodgeConjecture` and `Other` module, except those passed
  over. Constructors and recursors are not sent on their own: the kernel makes them from the type, and the tool compares.
  Each module is checked against its imports as the build saw them: a proof, or a definition body, that an import
  does not export is not visible.
* Passed over, as in `leanchecker`: `partial` and `unsafe` definitions. In this build they are 226 helper definitions
  that Lean makes for running code, to which no theorem refers. Each one is named in the log with its reason.
* Not passed over: a further copy of a theorem that is already present under the same name and type. It is sent to the
  kernel on its own, under a temporary name, and counted as a duplicate.
* A separate comparison in every shard confirms that what a module sees of its imports agrees with the full compiled files
  of those imports. The imports from this repository are themselves replayed, in the same shard or another one.
* Trusted: Lean core, Mathlib and the other packages pinned in `lake-manifest.json` (the list is at the top of
  `tools/ReplayView.lean`), and the Lean kernel itself, which is the one of the build.
* `tools/ScanBuild.lean` reads the compiled files without the kernel. It fails if a declaration uses an axiom other than
  `propext`, `Classical.choice` and `Quot.sound`, and it counts the declarations of each module.
* `tools/replay/check_coverage.py` reads all logs and fails unless every module, and every declaration in it, is
  accounted for exactly once, from the same build archive, in agreement with that count.
* `tools/replay/controls.py` and `tools/replay/control_release.sh` are the negative controls: small builds that hold a
  false theorem, damaged files, altered logs, and altered proofs in the release build. They run before any shard, and the
  run fails if one of them is accepted.
* A run with a list of shards is a pilot. It ends with `COVERAGE-INCOMPLETE` and is red on purpose: one of its jobs fails
  by plan, to show that the coverage step then refuses the run. Its logs are not counted in the full run.

This is a second pass through the same kernel over a build that we made ourselves. It does not protect against every
deliberate forgery of the compiled files.

The replay starts from the output of the full build.

**Result: passed on the release sources** (run 51874570428, commit `3cf0b86c5d`, 26 December 2026, 107 shards, on the
output of full build run 51870368204). The coverage step accounts for all 22,445 modules. 262,711 constants were sent to the
kernel again and accepted, 226 were passed over as described above, and there were no duplicates. The build archive has
sha256 `8a8fa92b634980d5b89fa1fcc0a4f23de4c3254605b48e3e512d911a28084d36`.

An earlier full replay at commit `57fd3cbcd4` (run 51814936103, 25 December 2026) gave the same counts; the commits between
the two change comments, `NOTICE` and the build tooling. In that earlier run, shard 107 was run twice:

In the first attempt GitHub lost contact with the runner of that shard, no log was written, and the
coverage step refused the run because that log was missing. The failed jobs were then re-run once, at the same commit, on
the same build archive and with the same list of shards. This repeated shard 107 and the coverage step only; the
logs of the other 106 shards are those of the first attempt.

The longest shard took 79 minutes. The highest memory use of one shard, without file cache, was 13,016 MB, and the highest swap
use was 10,919 MB. No shard ran out of memory.

## Licence

Apache License 2.0; see `LICENSE` and `NOTICE`. Ported trees keep their own licence files and headers.

## Citation

If you use this formalization, cite the paper above and this repository (machine-readable metadata in
`CITATION.cff`):

> Benjamin Severn, *g34-lean: a Lean 4 formalization of the G34 paper*, version 1.0, 2026.
> doi:[10.5281/zenodo.25755864](https://doi.org/10.5281/zenodo.25755864); https://github.com/benzsevern/g34-lean (tag v1.0). Contact: Benjamin Severn, benzsevern@gmail.com.
