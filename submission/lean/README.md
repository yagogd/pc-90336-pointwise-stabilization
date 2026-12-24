# Deciding Explosiveness and Pointwise Stabilization for Periodic Abelian Sandpiles on the Square Lattice

**Lean 4 supplementary material · Yago García-Argüelles · Version 1.0**

This archive contains the complete first-party Lean source, the public problem statements, executable functions, tests, reproduction tools and the records of a clean verification. The companion preprint gives the mathematical proofs in English. No compiled Lean libraries are included. Start with [Questions.lean](Arena/Questions.lean), then [Answers.lean](Arena/Answers.lean). The [correspondence index](CORRESPONDENCE.md) links individual results to the source files.

## Reproduce the verification

Use a fresh extraction into a short writable path. Run the following commands in the directory containing this file and `lakefile.toml`. The Python scripts use only the standard library. The test run used 64-bit Windows, Python 3.12.10, Git 2.43.0.windows.1 and the Lean 4.37.0 release. Use Python 3.10 or later, Git, an Internet connection for public dependencies and a working Lean 4.37.0 toolchain including Lake and `leanchecker`. The public cache step uses the Lean build tools, including a C toolchain, and access to the Mathlib cache. Allow disk space for the toolchain, Git trees and dependency objects.

- Use [elan](https://github.com/leanprover/elan) with `elan toolchain install leanprover/lean4:v4.37.0` or place the `bin` directory from the [official release](https://github.com/leanprover/lean4/releases/tag/v4.37.0) first on the executable search path. The file [lean-toolchain](lean-toolchain) selects this version with elan.
- [lake-manifest.json](lake-manifest.json) fixes all nine Git checkouts. Mathlib is at [b19a33db3379b26e9dd8e640ee93c4f0548fca0a](https://github.com/leanprover-community/mathlib4/commit/b19a33db3379b26e9dd8e640ee93c4f0548fca0a). Keep the manifest unchanged and do not run `lake update` for a reproduction.
- Run in a shell without project-specific `LEAN_PATH`, `LEAN_SRC_PATH`, `LAKE_PACKAGES_DIR` or toolchain overrides. For the recorded concurrency, set `LEAN_NUM_THREADS=1` before the commands. Use `$env:LEAN_NUM_THREADS = '1'` in PowerShell or `export LEAN_NUM_THREADS=1` in a POSIX shell. For a separate dependency cache set `MATHLIB_CACHE_DIR` to an unused, writable absolute directory. This was done in the recorded run.
- Here `python` means the Python 3 interpreter. On systems where that command is `python3`, use it consistently. Run the steps in order, stopping on any nonzero exit status.

~~~text
git --version
python --version
lean --version
lake --version
python -B verify.py --integrity-only
python -B fetch.py
lake exe cache get Mathlib.Computability.PartrecCode
python -B fetch.py --check
lake --wfail --no-cache --fail-fast build Arena
lake env python -B verify.py --batch 12
lake env lean -j1 Dependencies.lean
python -B fetch.py --check
python -B verify.py --integrity-only
lake env leanchecker --fresh --verbose Arena
~~~

[fetch.py](fetch.py) uses a shallow fetch of each public revision in the manifest, verifies the checked-out Git commit and checks for tracked changes. The cache command obtains public dependency objects for the imported Mathlib module. The local development is built from source. The build flag `--no-cache` disables Lake's build cache for that invocation. It does not erase the public dependencies just fetched. The dependency-printing command produces a long tab-separated listing. Redirect it to a new file outside the extraction for comparison. Order of entries and compiler-generated names can depend on the environment.

[verify.py](verify.py) checks both hash inventories, the transitive local import closure of [Arena.lean](Arena.lean) and the presence of the compiled local modules. It runs the tests and asks LeanChecker to replay each module with its imports. The batch size controls process reuse. Reducing it to 1 can help under memory pressure. The final command above is a second, separate check with a fresh kernel environment and the imported declarations. It can take substantial time and memory. Success is indicated by the exit codes. The expected module count and sample output are recorded in [the verification report](VERIFICATION.md).

For a targeted inspection after building, use one of these commands. The first stops after the tests. The second runs the module-by-module replay. Neither performs the additional `--fresh` check.

~~~text
lake env python -B verify.py --tests-only
lake env python -B verify.py --kernel-only
lake env lean -j1 WorkedExample.lean
lake env lean -j1 FinalChecks.lean
~~~

## What each function means

All six names in the table are in `Arena.Questions`. Import `Arena` to use them together. The definitions and proof statements are linked separately to make the conventions easy to check.

| Function | Domain and answer | Main proof locations |
|---|---|---|
| `decideLevine` | Stable table. True iff **some** positive integer mass at the origin makes every site topple infinitely often. Primitive recursive. | [Answers](Arena/Answers.lean), `levine_correct`, `decideLevine_pr` |
| `decidePC` | Nonnegative table and given additions. True iff the origin topples finitely often. Equivalent to a common finite bound on all counts for this input. Computable. | [Answers](Arena/Answers.lean), `pc_correct`, `decidePC_comp` |
| `decideSite` | Same request and a physical site. True iff that site topples **infinitely** often. Computable. | [Answers](Arena/Answers.lean), `site_correct`, `decideSite_comp` |
| `criticalMass` | Stable table. The least positive explosive mass or 0 if there is none. Computable. | [Consequences](Arena/Consequences.lean), `criticalMass_correct`, `criticalMass_least`, `criticalMass_comp` |
| `decideWork` | Nonnegative table and given additions. True iff the lengths of all legal finite firing sequences have a common bound. Computable. | [WorkDecision](Arena/WorkDecision.lean), `work_correct`, `decideWork_comp` |
| `decideRobust` | Stable table. True iff every finite addition gives finite total work, with the work bound allowed to depend on the addition. Primitive recursive. | [WorkRobustDecision](Arena/WorkRobustDecision.lean), `robust_correct`, `decideRobust_pr` |

In particular, `levine`, `pc90336` and `lupercio` in that namespace are proofs of the three propositions of [Questions](Arena/Questions.lean). The first two questions have different input quantifiers. The two site questions have opposite output conventions. Infinite activity at one site propagates to all sites. Infinitely many distinct sites can fire without infinite activity at any one site.

The machine statements `machines`, `criticalMass_machine`, `work_machine` and `robust_machine` exhibit existence of one partial recursive code per function, with a finite evaluation time for every encoded input. The code quantifier comes before the input. [Runtime](Arena/Runtime.lean) gives further interfaces for full-rank oblique periods and legal words. [WordsFair](Arena/WordsFair.lean) treats fairness, and [Rounds](Arena/Rounds.lean) proves agreement of the physical recurrence with the cumulative count dynamics.

## Supplying a table and an addition

A `Rectangle` is `(p, q, columns)` with positive periods. The entry `columns[i][j]` is the height at residue `(i,j)`, indexed from zero. Use `p` columns of length `q`. Missing entries default to zero and extra entries are ignored. A `Request` is the pair of this table and a list of `((x,y), amount)`. Coordinates are arbitrary integers in the physical plane. The amounts are natural numbers. Multiple entries at one physical site add, and the empty list is allowed. Only the background repeats. Even for a period of one or two the dynamics use all four physical incidences. Initially unstable periodic tables are allowed for `decidePC`, `decideSite` and `decideWork`.

[PaperInput](Arena/PaperInput.lean) proves the conversion to the internal type `Arena.Input`. That type stores the *predecessors* of the two periods. Its stable decoder reduces heights modulo four, which leaves an already stable table unchanged. The nonnegative interface uses the unreduced heights, including for the preliminary torus evolution in [Torus](Arena/Torus.lean). [Original](Arena/Original.lean) proves that the list representation covers all and only finitely supported nonnegative additions. [FiniteBasisBridge](Arena/FiniteBasisBridge.lean) explains the separate basis encoding, for which invalid presentations return false. Do not mix the period conventions.

## Small examples

[WorkedExample.lean](WorkedExample.lean) exercises all six functions. With rows of threes alternating with rows of zeroes, one grain at the origin activates its whole row once. The Boolean results in the order Levine, pointwise, infinite at a site, finite work, robustness are `[false, true, false, false, false]`. In its last example only the origin and its western neighbour fire. The two short tests in [WorkDecision](Arena/WorkDecision.lean) are inconclusive. The general search accepts the input. A proposed stabilizer recording only the origin fails, while the two-site witness passes. The expected evaluations are checked by `#guard_msgs`.

For a new experiment, put the following in a fresh file alongside `Arena.lean` and use `lake env lean -j1` with the new file's name.

~~~lean
import Arena
open Arena.Questions
#eval decidePC ((1, 2, [[5, 1]]), [])
#eval decidePC ((1, 2, [[5, 1]]), [((-2, 7), 1)])
#eval decideWork ((1, 2, [[5, 1]]), [])
#eval criticalMass (1, 1, [[3]])
~~~

The outputs are `true`, `false`, `false` and `1`. In the first example the table becomes all threes after one round, with infinitely many sites firing in that round. For a proof beyond these evaluations see [Contrasts](Arena/Contrasts.lean).

## Scope and license

The decisions concern deterministic nearest-neighbour dynamics on the square lattice, nonnegative physical heights, and additions without removals. A theorem of total computability does not guarantee a feasible running time. The exhaustive procedures can exceed real memory and time limits even on small inputs. Reproducing the proofs requires no run of the largest exhaustive searches.

The first-party Lean and Python code and the accompanying verification documentation are distributed under [Apache License 2.0](LICENSE). Dependencies are retrieved separately and retain their own licenses. The companion article and its original figures are under CC BY 4.0. The article explains the human direction and AI contributions, including autonomous production of the mathematical arguments, Lean development and internal checks. No external peer review is asserted.
