# PC-90336: pointwise stabilization is decidable for periodic square-lattice sandpiles

**Question** ([PC-90336](https://openrsi.foundation/openrsi-physics/#commons/p/PC-90336),
[issue #3091](https://github.com/OpenRSI-Foundation/physics-commons/issues/3091); posed by
E. Lupercio, arXiv:2612.09288v1 §9). The input is a doubly periodic nonnegative integer table on
`Z²` and a finite list of nonnegative grain additions. Run the abelian sandpile with threshold 4.
Is there one algorithm, halting on every input, that decides whether the origin topples only
finitely often?

**Result: yes.** There is a total computable function that decides it, for every periodic
background (including initially unstable ones) and every finite list of additions. The same answer
decides whether all topplings are uniformly bounded; when it is negative, every site topples
infinitely often.

```lean
theorem Arena.Questions.pc90336 : PC90336
```

The statement `PC90336` is defined in a 71-line file that imports only Mathlib. The proof is
checked by the Lean 4 kernel, has no hypothesis, and uses only `propext`, `Classical.choice` and
`Quot.sound`.

## Check it in three steps

1. **Is it the right statement?** Read [`Arena/Questions.lean`](submission/lean/Arena/Questions.lean)
   and the clause-by-clause [`theorem-map.md`](theorem-map.md).
2. **Is it proved?** Rebuild and replay (below), or read our clean-room transcript,
   [`check_output.txt`](check_output.txt).
3. **How does the algorithm work?** Theorem B and §24.2 of [`submission/paper.pdf`](submission/paper.pdf).

## Reproduce

Requirements: Git, Python ≥ 3.9, [elan](https://github.com/leanprover/elan) (installs the pinned
Lean 4.37.0), network access, about 8 GB of free disk and
8 GB of free memory (each Lean process that loads the library needs about 4.5 GB; do not run two of
the commands below at once).

```bash
cd submission/lean
python -B verify.py --integrity-only                      # file hashes
python -B fetch.py                                        # pinned dependencies
lake exe cache get Mathlib.Computability.PartrecCode      # prebuilt Mathlib
lake --wfail --no-cache --fail-fast build Arena           # build the whole library
lake env python -B verify.py --batch 12                   # tests, axiom audit, kernel replay
lake env leanchecker --fresh --verbose Arena              # second replay, empty environment
```

To check only the main theorem and its axioms:

```bash
lake build Arena.Answers
lake env lean ../../check/PC90336Check.lean
```

On the machine used for `check_output.txt` the full sequence took about 35 minutes.

## Contents

| Path | What it is |
|---|---|
| [`submission/paper.pdf`](submission/paper.pdf), `submission/paper-source/` | Full paper (80 pages); it also treats Levine's explosiveness problem, which is not part of this submission |
| [`submission/lean/`](submission/lean/) | Complete Lean formalization, byte-identical to the Zenodo archive |
| [`theorem-map.md`](theorem-map.md) | Problem statement ↔ formal statement ↔ proof |
| [`check/`](check/) | Separate AI audit of the statement, its Lean test files, and a one-file entry point |
| [`check_output.txt`](check_output.txt) | Output of the clean-room verification |
| [`PRIOR-WORK.md`](PRIOR-WORK.md) | What is new relative to Lupercio and to Zhang–Cui (#3359) |
| [`trace/`](trace/) | Selected original events of the research sessions, with timestamps |
| [`log.md`](log.md) | Chronology |
| [`METHODS.md`](METHODS.md) | Models, settings, time, tokens, cost, human and AI roles |
| [`REFERENCES.md`](REFERENCES.md) | Sources |

## Publication

Zenodo, version 1.0: https://doi.org/10.5281/zenodo.25506133

## Status and limits

- A **decidability** result. No complexity bound and no practical solver: the compiled decision
  function exhausts memory on some inputs that have only a 2×2 table.
- Square lattice, periodic nonnegative backgrounds, addition of grains.
- Produced by AI systems under the author's direction (see [`METHODS.md`](METHODS.md)). The
  mathematics has not been verified by a human and the paper is not peer reviewed. The Lean kernel
  checks the formal statement; both of our kernel replays use the same kernel implementation.

## License

Text, paper and data: CC BY 4.0. Code, including all Lean sources: Apache-2.0. See
[`LICENSE`](LICENSE) and [`LICENSES/`](LICENSES/). Third-party dependencies (Mathlib and others)
are downloaded from their own repositories under their own licenses.

Author: Yago García-Argüelles.
