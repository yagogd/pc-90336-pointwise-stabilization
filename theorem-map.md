# Theorem map: PC-90336 ↔ Lean

Everything needed to judge whether the formal statement is the right one is in **one file of 71
lines that imports only Mathlib**: [`Arena/Questions.lean`](submission/lean/Arena/Questions.lean).
The theorems that prove it are in [`Arena/Answers.lean`](submission/lean/Arena/Answers.lean).
A reviewer does not need to read the other modules to check the *statement*; the Lean kernel
checks the *proof*.

## The main theorem

```lean
def PC90336 : Prop :=
  ∃ d : Request → Bool, Computable d ∧ ∀ z, 0 < z.1.1 → 0 < z.1.2.1 →
    (d z = true ↔ finiteAt (initial z) (0,0)) ∧
    (d z = true ↔ ∃ B : Nat, ∀ x t, (rounds (initial z) t).2 x ≤ B) ∧
    (d z = false ↔ ∀ x, infiniteAt (initial z) x)

theorem pc90336 : PC90336 := ⟨decidePC, decidePC_comp, pc_correct⟩
```

Fully qualified name: `Arena.Questions.pc90336`. Axioms: `propext`, `Classical.choice`,
`Quot.sound`. There is no hypothesis on the theorem and no project-declared axiom.

## Clause-by-clause correspondence

Problem text: [issue #3091](https://github.com/OpenRSI-Foundation/physics-commons/issues/3091).

| Problem statement | Lean | Where |
|---|---|---|
| Positive integers `P, Q` | `Rectangle = Nat × Nat × List (List Nat)`, hypotheses `0 < z.1.1`, `0 < z.1.2.1` | `Questions.lean` |
| A `P×Q` table of nonnegative integers, repeated over `Z²` | `tiled a x = columns[x.1 mod P][x.2 mod Q]` (`Int` modulus, so negative coordinates are correct). Missing entries read as 0, so every input has a meaning. | `tiled` |
| No a priori bounds; table need not be stable | Entries are arbitrary `Nat`. No hypothesis on heights appears in `PC90336`. | `PC90336` |
| Finite list of sites with nonnegative additions | `List (Point × Nat)`; repeated sites are summed | `Request`, `initial` |
| `H = b + σ` | `initial z x = tiled z.1 x + (sum of the listed additions at x)` | `initial` |
| Parallel rounds: every site with ≥ 4 grains sends one to each of 4 neighbours | `fires h x = if 4 ≤ h x then 1 else 0`; `after h x = h x − 4·fires h x + (fires of the four neighbours)` | `fires`, `after`, `rounds` |
| No sink, no boundary | The state is a function on all of `Int × Int` | `Point`, `Grid` |
| `u(0) < ∞` | `finiteAt (initial z) (0,0) := ∃ B, ∀ t, count at (0,0) after t rounds ≤ B` | `finiteAt` |
| "Equivalently, the supremum over finite legal sequences" | `Arena.Questions.rounds_eq` (the rounds of the question file are the library's counter) with `Arena.word_threshold_iff_count` (a legal sequence with ≥ k firings at x exists iff the counter reaches k) | `Rounds.lean`, `Words.lean` |
| One algorithm that halts on every input | `Computable d` (Mathlib's notion, built on partial recursive functions); `Arena.Questions.machines` additionally gives one `Nat.Partrec.Code` that terminates on every encoded input | `decidePC_comp`, `machines` |
| Correct in both directions | All three lines of `PC90336` are `↔` | `pc_correct` |
| Finite case has `sup_z u(z) < ∞` | Second equivalence | `Torus.pc_uniform` |
| Dichotomy: finite everywhere or infinite everywhere | Second and third equivalences | `propagates`, `pc_uniform` |

The equivalence between parallel rounds and legal sequences is also re-proved in a separate file
that imports only `Questions.lean`, and the whole problem statement is transcribed afresh and proved
equivalent to `PC90336`; see [`check/`](check/).

## Where the decision procedure is

`decidePC z = Arena.Runtime.pc (indexRequest z)`.

1. `indexRequest` (`PaperInput.lean`) re-encodes `P, Q` as `P−1, Q−1`; `start_eq` proves that the
   initial pile is unchanged.
2. `Torus.reduce` (`Torus.lean`) stabilizes the periodic background on the finite torus. If the
   background alone never comes to rest the answer is "does not stabilize"; otherwise the question
   is equivalent to the same question on a stable background with the same additions
   (`pc_reduction`). This is the step that handles initially unstable backgrounds.
3. `Runtime.Verifier.stable` (`RunDecision.lean`) decides the stable case: quick exits, then a
   geometric classification of the background, then for the remaining cases a search for a finite
   positive certificate in parallel with a finite negative certificate.
4. `Arena.lupercio` (`Lupercio.lean`) proves that a certificate search is total, computable and
   correct. The executable `Arena.Runtime.pc` is proved correct separately (`raw_correct`), so it is
   the same function and is computable too (`Runtime.Verifier.effective`).

The mathematical description of the same algorithm is §24.2 of the
[paper](submission/paper.pdf) (Theorem B), with its appendix mapping paper statements to Lean
declarations. [`submission/lean/CORRESPONDENCE.md`](submission/lean/CORRESPONDENCE.md) is the full
index and lists where the written proof and the formal proof take different routes.

## Related formal statements

| Statement | Declaration |
|---|---|
| Lupercio §9 at any supplied site (true = fires infinitely often) | `Arena.Questions.lupercio` |
| Same decision for a period lattice given by any two independent vectors | `Arena.Runtime.pcBasis_correct`, `basis_computable` |
| A single machine that terminates on every input | `Arena.Questions.machines` |
| Levine's explosiveness problem (not part of this submission) | `Arena.Questions.levine` |

## What the theorem does not say

- No complexity or running-time bound. `Computable` is a statement of decidability; the general
  search can be astronomically expensive: some inputs with a 2×2 table already exhaust memory.
- Square lattice `Z²`, nonnegative heights, addition of grains only.
- Periodic backgrounds only. Non-periodic backgrounds, such as arbitrary stacks of switched bands,
  are outside the input format.
