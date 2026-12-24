# Checks of the formal statement

These files are not part of the Lean library; nothing imports them. They test that
`Arena.Questions.PC90336` says what the problem asks. They were written by a separate AI agent
(Claude Opus 5.6) while preparing this submission. That is **not** a human or independent expert
review. Full report: [`equivalence-audit.md`](equivalence-audit.md) (verdict: equivalent).

Run each file from `submission/lean`, after building, **one at a time** (each needs 3.5–4.5 GB of
memory):

```bash
lake env lean ../../check/T5_Official.lean
```

| File | What it does | Uses the decision theorem? |
|---|---|---|
| `PC90336Check.lean` | Prints the statement and the axioms of `pc90336` | yes (that is the theorem checked) |
| `T5_Official.lean` | Writes the problem again from the issue text and proves it equivalent to `PC90336` | the equivalence does not |
| `T1_Dynamics.lean` | Exact update rule, mass balance, five worked inputs with both answers | no |
| `T2_LegalFirings.lean` | Legal single firings give the same supremum as parallel rounds | no |
| `T3_Encoding.lean` | Every instance of the problem is an input, and conversely | no |
| `T4_Meta.lean` | Axioms, fully explicit statement, dependency walk | inspects it |
| `T6_Computable.lean` | `Computable` really excludes some functions of this type | no |

`expected-output/` holds the output obtained against the clean build.

**Running the decision procedure itself.** `decidePC` is a computability witness, not a practical
solver: some inputs with a 2×2 table already exhaust memory. The evidence for correctness is the
proof, not execution.
