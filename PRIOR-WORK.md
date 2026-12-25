# Relation to prior work

## Lupercio, arXiv:2612.09288v1 (6 December 2026)

Lupercio poses the question and proves, among other things:

- the dichotomy: after a finite nonnegative addition, either the odometer is bounded or every site
  topples infinitely often (Theorem 1.1);
- for each given `k`, whether `u(z) ≥ k` is decidable (Corollary 1.2);
- a bounded odometer is definable in Presburger arithmetic.

Together these give a *semi*-decision of stabilization. §9 asks how to decide which alternative
occurs.

**Added here:** that decision, as a total computable function for every periodic background and
every finite list of additions, with a Lean proof. The Lean theorem has no hypothesis and the
library declares no axiom, so it does not assume any result of the preprint.

## Zhang and Cui: #3091 (18 December) and #3359 (19 December)

[#3091](https://github.com/OpenRSI-Foundation/physics-commons/issues/3091) posted the numbered
question with partial results. [#3359](https://github.com/OpenRSI-Foundation/physics-commons/issues/3359)
is the accepted partial solution (grade B at the time of writing).

| | #3359 / #3091 | This submission |
|---|---|---|
| Pointwise decision, arbitrary periodic table (stable or not), arbitrary finite additions | Stated as open | **Decided** (`Arena.Questions.pc90336`) |
| Lupercio's six-site table with independent switches of its three-row bands | Decided for all finite additions (Theorem A) | Periodic members are covered. **Non-periodic switch patterns are not**: they are outside the input of PC-90336 and outside our theorem |
| Explicit bound `2·\|supp σ\| + 1` and odometer formula on that family | Yes | No |
| Implemented practical solver | Yes, for that family | No practical solver for the general case |
| Upper solutions periodic in a prescribed direction (Theorem B) | Decided for every periodic background; sufficient for planar stabilization, not necessary | We decide planar stabilization itself; we do not claim their periodic-barrier language or per-site cap |
| Two/three tables, cold lines, binary-closure cases (#3091) | Decided under stated conditions | Pointwise decisions on periodic inputs are special cases |
| Formula for the pinned envelope `C_b(g)`; failure of a single Presburger formula in `n` (#3091) | Yes | Not claimed here |
| Verification | Written proofs, scripts | Lean 4 formalization checked by the kernel |

So this submission settles the question that #3359 lists as open, and does not replace its
quantitative results on the moving-front family.

## Independence and timing

In the recorded research sessions, Zhang and Cui's work first appears at 2026-12-21 00:02 UTC,
during the adversarial audit of a candidate proof that had been written by 2026-12-20 22:48 UTC
(see [`trace/actions.jsonl`](trace/actions.jsonl) and [`log.md`](log.md)). The candidate proof was
repaired and formalized after that date. Lupercio's preprint was available to the research from the
start. Their public work is earlier in time than ours, and this note makes no priority claim over
anything they proved.

## Other literature

The general explosiveness question for periodic backgrounds (Levine) and the decidability
conjecture of Cairns (arXiv:1508.00161, §2.5) are neighbouring problems. The literature search
behind the paper was carried out up to 21 December 2026. On 25 December the arXiv listing and the
Physics Commons issues were searched again. Neither search found an earlier proof of the general
pointwise decision; this does not establish priority.
