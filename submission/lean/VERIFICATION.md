# Verification report

This report describes one run on the exact source files of this archive. The run started from a new directory with no compiled project files, new Git checkouts of the nine locked dependencies and a new dependency cache.

## Result

Every command finished with exit code 0.

- The library has **555 modules**. The Lean kernel accepted all of them when replayed one by one against their imports.
- The audit examined **13,260 project declarations**, of which Lean classifies 10,750 as theorems. The counts include generated declarations.
- The only axioms found were `propext`, `Classical.choice` and `Quot.sound`. The audit also rejects any axiom declared by the project.
- All nine test files passed.
- The second replay, with `--fresh`, reloaded the aggregate module and its imports from an empty environment and accepted it.
- 28 generated unsafe or partial declarations are excluded from kernel replay by Lean's own policy. The verification log names them. No theorem depends on them as an axiom.

## Commands

| Step | Command | Wall time (s) | Exit code |
|---|---|---:|---:|
| 01-git | `git --version` | 0 | 0 |
| 02-python | `python --version` | 0 | 0 |
| 03-lean | `lean --version` | 0 | 0 |
| 04-lake | `lake --version` | 0 | 0 |
| 05-inventory | `python -B verify.py --integrity-only` | 0 | 0 |
| 06-download | `python -B fetch.py` | 22 | 0 |
| 07-dependencies | `lake exe cache get Mathlib.Computability.PartrecCode` | 135 | 0 |
| 08-lock | `python -B fetch.py --check` | 1 | 0 |
| 09-build | `lake --wfail --no-cache --fail-fast build Arena` | 657 | 0 |
| 10-verify | `lake env python -B verify.py --batch 12` | 635 | 0 |
| 11-graph | `lake env lean -j1 Dependencies.lean` | 17 | 0 |
| 12-recheck | `python -B fetch.py --check` | 0 | 0 |
| 13-integrity | `python -B verify.py --integrity-only` | 0 | 0 |
| 14-fresh | `lake env leanchecker --fresh --verbose Arena` | 175 | 0 |

The run used Windows-11-10.0.26300-SP0, Python 3.12.10, Lean 4.37.0 and one Lean thread, on a machine with 16 logical processors that was also doing other work. Times are therefore not a benchmark. The largest sampled memory use of the process tree was 3.1 GiB. Sampling can miss short peaks.

## Files

- `verification/` contains the output of each step. Local directory names were replaced by `./` and `<work>/`. Nothing else was changed apart from line endings.
- `verification/summary.json` has the times and sampled resource use.
- The output of `Dependencies.lean` (step 11) is omitted because of its length, 2.3 MB. You can regenerate it with the command in the table.
- `sources.sha256` lists the digests of the source files that were checked. Its own SHA-256 is `b380b299513ff0f4560e7b0da069e8ae1781c9d336dbd1860669a86d348b4725`.
- `files.sha256` also covers the documentation and these records.

## What this does not show

Both replays use the same Lean kernel, so they are not a check by an independent kernel implementation. The run does not certify the hardware, the operating system or the native compiler. It does not check the prose of the article or any claim of priority. It is not an external review.
