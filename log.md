# Research log

All times are UTC, December 2026, taken from the session logs. This log was compiled on
24 December from those logs; quotations of what was written at the time are in
[`trace/actions.jsonl`](trace/actions.jsonl).

## External context

- 6 Dec: Lupercio posts arXiv:2612.09288v1; §9 asks how to decide stabilization.
- 18 Dec 14:24: Zhang and Cui post the question as PC-90336 (#3091) with partial results.
- 19 Dec 01:57: Zhang and Cui submit #3359 (partial result).

## Phase I — 20 Dec, 15:38–19:18

- Question split into the infinite decision problem and a finite-board complexity question.
- Special results: exact threshold on Lupercio's six-site example (16 grains stabilize, 17
  explode); decision for any finite additions on that wedge background; exhaustive treatment of
  small periods; obstructions to single-Presburger-formula approaches.
- Failed or abandoned: a generalization of the strip method (refuted by the wedge); no uniform
  additive error bound, so the general case stayed open.

## Independent assessment — 20 Dec, 19:03–19:12

- Claude Sonnet 5.5, read-only: both general problems judged far from solved. It proposed three
  intermediate lemmas: (A) effective bound on neighbour differences, (B) effective growth polygon
  with a uniform additive error, (C) a computable odometer bound for stabilizable inputs.

## Phase II — 20 Dec, 19:48–22:48

- The human relayed lemmas A, B, C and redirected the campaign to the infinite problem.
- A game-theoretic test for the polygon; contact paths and periodic strips for the conditions at
  infinity.
- Counterexample: background `312/133` with 6 grains at each of two sites explodes although a field
  satisfying all local and pairwise-difference inequalities exists. The condition at infinity is
  needed.
- A two-column indexing error in an earlier proof found and fixed.
- 22:48: first candidate proof of both decision problems, labelled as unverified.
- 21:51: second read-only check by Claude Sonnet 5.5: candidate, not theorem.

## Phase III — 20 Dec 23:58 – 21 Dec 00:58: adversarial audit

- 00:02–00:08: Zhang and Cui's public work found and compared.
- A false sentence in an auxiliary note corrected; an invalid periodicity inference about walls
  refuted by a counterexample and repaired by periodizing first.
- Verdict: the candidate survives; nothing formally verified.

## Phase IV — 21 Dec, 01:11–02:34: first Lean phase

- Faithful specification; rounds ↔ legal words; reduction from unstable to stable tables.
- A sign error in the manuscript's mass-transfer step found.
- The general decision procedures remained unformalized.

## Phase V — 21 Dec, 11:34–17:42: formalization completed

- 11:39: PC-90336 re-read: a specific finite list, unstable tables allowed.
- Point-polygon case; then Levine's theorem (13:18); then the reduction of PC-90336 to a finite
  rejection certificate for polygons (13:49).
- 14:05: harness restart; a kernel replay later ran out of memory and was split into batches.
- 15:07: both general theorems compile. 17:40: kernel accepts all 545 modules.

## Phase VI — 21 Dec, 18:11–23:00: audit and release

- Attribution corrected (Lupercio posed the question; Zhang and Cui posted PC-90336).
- AI referee agents found places where the written proof, read literally, was too strong
  (cylinder test, separation argument, periodic-stabilizer cell); the text was corrected. The Lean
  statements and proofs of the main theorems did not change.
- After the lead agent stopped, Claude Opus 5.6 compared paper and Lean, rebuilt from clean and
  packaged. Zenodo record published at 23:22.

## 24 Dec: preparation of this submission

- Release files re-downloaded from Zenodo and compared by checksum.
- Clean-room rebuild and kernel replay: [`check_output.txt`](check_output.txt).
- Separate audit of the equivalence between the formal theorem and the problem statement:
  [`check/`](check/).
