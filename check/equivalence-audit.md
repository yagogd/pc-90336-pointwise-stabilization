# Equivalence audit: PC-90336 and `Arena.Questions.pc90336`

> Copy of the audit report written on 24 December 2026 before this repository was finalized.
> Paths such as `sources/...` and `logs/...` refer to the author's working folder. The two wording
> changes proposed in section 9 were applied to `theorem-map.md`. The test files T1–T6 are in this
> folder; T7–T9 (execution and replay tests) are kept by the author and available on request.

Date: 24 December 2026. Auditor: Claude (Opus 5.6), an AI agent working as the review sub-agent for this submission. This is not a human or expert review.

## 1. Verdict

**EQUIVALENT.**

- The proposition `Arena.Questions.PC90336` holds if and only if one program halts on every input of PC-90336 and decides whether u(0) < ∞.
- The theorem `Arena.Questions.pc90336` proves that proposition. It has no hypotheses and covers every input the problem allows: all positive P and Q, all nonnegative tables including unstable ones, and all finite lists of nonnegative additions.

So the Lean theorem answers the posted question, affirmatively and in full generality.

The equivalence does not rest only on my reading. I wrote the problem again from the issue text with my own definitions, down to the integer that codes each input. Lean then proved `Official.Decided ↔ Arena.Questions.PC90336` without using the decision theorem (test T5). What remains for a human reader is to compare about 60 lines of definitions, printed in section 6.1, with the English text.

### Findings, most severe first

1. **No mathematical problem.** I found no gap, weakening, mistranslation or vacuity.
2. **The program is not practical, even for some 2×2 tables.** For P = Q = 2 and the table `[[5,1],[2,1]]`, `decidePC` has to build a list of 256⁴ = 4,294,967,296 candidate tables before it can answer (section 6.7). When I evaluated that test, the machine ran out of memory. This does not affect decidability, and the paper claims no practical running time. The submission must not suggest that a reviewer can simply run the program on any small input.
3. **The legal-sequence reading is proved, but not as one theorem about the question file.** The development proves it in two theorems, which should be cited together (section 4.2).
4. **Two sentences of the draft `repo/theorem-map.md` should be tightened** (section 9).

## 2. What was compared

| Item | Version |
|---|---|
| Problem | GitHub issue #3091 (18 December 2026), local copy `sources/issue-3091.md`; site data `data/commons_founding.json`, entry `PC-090336` |
| Lean development | Zenodo record 25506133, version 1.0, `lean-verification.zip`, MD5 `bc14261528469ef752b94c5abbf7fa2c` |
| Statement file | `Arena/Questions.lean`, 71 lines, SHA-256 `2ee17d3b73f7c1cdc62c0a83cc3bc9327e7fe91e3299def88cefb17773d99606` |
| Theorem file | `Arena/Answers.lean`, SHA-256 `aed7c8120003ffdb2196ffc9943787ba243c7ac16bf847b52af5544b9f2ce0b5` |
| Lean and Mathlib | Lean 4.37.0 (commit `8ace68f1`); Mathlib `b19a33db3379b26e9dd8e640ee93c4f0548fca0a` |
| Paper | `sources/paper.txt` and the LaTeX sources of the same record |
| Preprint cited by the problem | E. Lupercio, arXiv:2612.09288v1, §§1-2, Theorem 1.1, §9 |

The six requested checks are answered here: (1) clause map, sections 3 and 4.3; (2) legal sequences, section 4.2; (3) encoding, section 4.1; (4) hypotheses and axioms, section 4.5; (5) both answers occur, sections 6.3 and 6.7; (6) paper and correspondence index, section 8.

The statement under audit:

```lean
def PC90336 : Prop :=
  ∃ d : Request → Bool, Computable d ∧ ∀ z, 0 < z.1.1 → 0 < z.1.2.1 →
    (d z = true ↔ finiteAt (initial z) (0,0)) ∧
    (d z = true ↔ ∃ B : Nat, ∀ x t, (rounds (initial z) t).2 x ≤ B) ∧
    (d z = false ↔ ∀ x, infiniteAt (initial z) x)
```

## 3. Clause by clause

Problem text: `sources/issue-3091.md`. `Q:n` is line n of `Arena/Questions.lean`, `A:n` of `Arena/Answers.lean`. The tests T1 to T9 are in section 6.

| Problem | Lean | Judgement |
|---|---|---|
| "positive integers P, Q" | `Rectangle := Nat × Nat × List (List Nat)` (Q:16) with hypotheses `0 < z.1.1`, `0 < z.1.2.1` (Q:61) | Exact. For P = 0 or Q = 0 the program still halts, and the theorem promises nothing about its answer. |
| "a P×Q table of nonnegative integers" | `List (List Nat)`, a list of columns, read with `getD … 0` (Q:16, Q:22) | Every P×Q table occurs (T3 `every_instance`). Short lists are padded with 0 and extra entries are ignored, so malformed lists are still legitimate inputs (T3 `every_request`). |
| "defining b(x,y) by repetition on ℤ²" | `tiled` (Q:19-22): column `x mod P`, entry `y mod Q` | Exact. `%` on `Int` with a positive modulus gives a value in `[0, P)`, also for negative coordinates (T3 examples). |
| "a finite list of sites with nonnegative integer additions σ, extended by zero elsewhere" | `List (Point × Nat)` (Q:17), summed in `initial` (Q:27-28) | Exact. Repeated sites add up. Every finitely supported σ occurs, including σ = 0 (T3; also `Arena.deposit_coverage`, `Original.lean:44`). |
| "All data are exact, with no a priori bounds" | one `d`, then `∀ z : Request` (Q:61); entries are arbitrary `Nat` | Exact. |
| "The periodic table need not initially be stable" | no hypothesis on heights in `PC90336` (Q:60-64); the separate `Levine` statement does have one (Q:54) | Exact. |
| "Axis periods suffice because any full-rank period lattice contains such periods" | input uses axis periods; `covers` (`PaperInput.lean:46`) proves that they reach every full-rank periodic background | Handled. `Runtime.pcBasis_correct` (`Runtime.lean:45`) also decides inputs given by an arbitrary basis. |
| "Start with H = b + σ" | `initial z x = tiled z.1 x + Σ …` (Q:27-28) | Exact. |
| "every site with at least four grains sends one grain to each of its four axial neighbours, once in that round" | `fires` (Q:30), `after` (Q:32-35), `rounds` (Q:37-41) | Exact and simultaneous: every occurrence of `fires` in `after` reads the old heights. The truncated subtraction never truncates, because `fires h x = 1` only when `4 ≤ h x` (T1 `after_exact`; `fires_affordable`, `Rounds.lean:10`). |
| "There is no sink or boundary" | the state is a function on all of `Int × Int` (Q:14-15) | Exact. Grains are conserved at every site (T1 `mass`; `physical_balance`, `Rounds.lean:69`). |
| "u(z) ∈ ℕ ∪ {∞} for the limiting number of firings at z (including zero)" | second component of `rounds h t`; `finiteAt h x := ∃ B, ∀ t, count ≤ B` (Q:44-45) | Exact. The count never decreases, so it is bounded if and only if it has a limit in ℕ (T1 `finiteAt_iff_limit`). |
| "Equivalently, take the supremum over finite legal sequences of individual firings" | not part of `PC90336`; proved by `rounds_eq` (`Rounds.lean:31`) with `word_threshold_iff_count` (`Words.lean:209`) | Proved in the development for every pile. See section 4.2. |
| "one algorithm that halts on every input" | `∃ d : Request → Bool, Computable d ∧ ∀ z, …` (Q:61) | Exact. `d` is a total function chosen before the input, and `Computable d` means that one partial recursive program computes it. T5 turns this into one `Nat.Partrec.Code` that halts on every coded input. |
| "and decides whether u(0) < ∞" | `d z = true ↔ finiteAt (initial z) (0,0)` (Q:62) | **This line alone is the question.** |
| "Prove decidability or undecidability" | `theorem pc90336 : PC90336` (A:60) | Decidable. |
| "Finiteness at one site implies finiteness at all sites" | third clause (Q:64); `propagates` (`Dynamics.lean:105`) | Proved, not assumed. |
| "the finite case even has sup u(z) < ∞" | second clause (Q:63); `pc_uniform` (`Torus.lean:535`) | Proved, not assumed. |
| "take every fourth row at height three and all other rows empty …" (finite answer, infinitely many firing sites) | request `((1,4,[[3,0,0,0]]),[((0,0),1)])` | The definitions give exactly the stated outcome (T1 `row_exact`, `row_finite`), and `decidePC` returns `true` (T7). |
| "a finite algorithm with a termination proof and correctness in both directions, including unstable periodic inputs" | `decidePC` (A:12), `decidePC_comp` (A:18), `pc_correct` (A:43) | All present. See section 4.3 for what "algorithm" means here. |

## 4. Points that needed an argument

### 4.1 Encoding

- **Every instance is covered.** T3 takes an arbitrary table `Fin P → Fin Q → Nat` with P, Q > 0 and an arbitrary σ that vanishes outside a finite list of sites. It proves that some `Request` has the same P and Q and the same pile at every site.
- **Nothing foreign is covered.** Conversely, every `Request` with positive periods is such an instance. Ragged lists and repeated sites only give several codes to one instance.
- **Negative coordinates** use the nonnegative remainder, so the table really repeats with periods P and Q (T3 `b_periodic`).
- **General period lattices** are not needed, because the problem itself gives the input by axis periods. They are handled anyway: T3 `every_lattice` and the project's `covers` show that every background with two independent periods is `tiled a` for some table `a` with positive periods.

### 4.2 Rounds and legal sequences

`PC90336` counts firings in parallel rounds. The problem says that the supremum over finite legal sequences of single firings gives the same u(z). This is **proved in the development, for every initial pile, periodic or not**:

- `Arena.Questions.rounds_eq` (`Rounds.lean:31`): the recurrence of the question file equals the library's internal counter `count`.
- `Arena.word_threshold_iff_count` (`Words.lean:209`): a legal sequence with at least k firings at x exists if and only if `count` reaches k at x. `Legal` (`Words.lean:48`) allows a firing only at a site that holds at least four grains at that moment.

No single theorem in the release says this in the vocabulary of `Questions.lean`. T5 `development_legal_sequences` joins the two in one line. T2 proves the same equivalence again from the definitions of `Questions.lean` alone, with my own definition of a legal sequence. The equivalence is also standard, and §2 of the preprint proves it.

### 4.3 What "one algorithm that halts on every input" becomes

In Mathlib, `Computable d` says that the total function `d`, read through the coding of its input and output as natural numbers, is `Nat.Partrec`: it belongs to the class generated by zero, successor, the two projections, pairing, composition, primitive recursion and unbounded search (`Mathlib/Computability/Partrec.lean:157, 231, 242`). This is the standard class of partial recursive functions, and each of them has a program `Nat.Partrec.Code` (`exists_code`, `PartrecCode.lean:530`). Since `d` is total, the program halts on every input.

- **The codings are Mathlib's standard ones.** The statement uses the structural instances for pairs, lists, `Nat`, `Int` and `Bool`. T4 checks this by `rfl`, and T5 writes the resulting integer out explicitly.
- **Classical reasoning does not weaken the claim.** The proof uses classical logic, as ordinary mathematics does. The danger would be a statement such as "for each input there is an algorithm", which is trivially true. Here the function comes first and all inputs after it, and T6 shows that `Computable` excludes some functions of this type.
- **The witness is explicit.** `decidePC` is a compiled Lean definition, not a function obtained by choice, and T7 runs it. Its unbounded searches use `Nat.find` with a proof that a witness exists (`RunSearch.lean:27, 36`). That proof is the termination argument.
- **One detail of the proof.** `decidePC_comp` does not analyse the text of that program. `Arena.lupercio` (`Lupercio.lean:16`) proves that a certificate search is computable and correct, and `Runtime.Verifier.effective` (`RunDecision.lean:61`) shows that `Runtime.pc` is the same function. This is legitimate, because being computable is a property of the function. It only means that `Computable decidePC` says nothing about the running time of the compiled program.

### 4.4 Extra clauses

The second and third clauses of `PC90336` go beyond the question. They follow from the first one by the dichotomy and the uniform bound, both proved in the development without the decision (`propagates`, `Dynamics.lean:105`; `pc_uniform`, `Torus.lean:535`). T5 proves `PC90336` equivalent to its first clause alone.

### 4.5 Hypotheses, axioms and external results

- **No hypothesis and no external theorem.** `pc90336` is a closed statement. Nothing is taken from Lupercio's preprint: the dichotomy and the uniform bound are proved in the project.
- **Axioms.** `propext`, `Classical.choice` and `Quot.sound`, by `#print axioms` and by a separate walk over all 16,877 constants that the theorem depends on (T4). The three names also appear for the bare statement, because Mathlib's definition of `Computable` already uses them.
- **Source search.** I searched every Lean file of the release for `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`, `partial`, `opaque`, `extern`, `csimp`, `reduceBool`, `trustCompiler`, `skipKernelTC`, `addDecl`, macros, notations and metaprograms. In the library these words occur only in comments and as hypothesis names. The only options it sets are `maxHeartbeats`, `maxRecDepth` and `synthInstance.maxSize`, which limit resources and do not affect soundness.
- **One exception outside the closure.** `FigureCheck.lean` uses `decide +kernel` for a figure of the other problem. `Arena.Answers` does not import it.

## 5. Attacks tried

| # | Attack | Outcome |
|---|---|---|
| 1 | The posted problem differs from the issue text | Refuted. In `data/commons_founding.json` (entry `PC-090336`) the *Statement* section is identical to issue #3091. One word differs in *Best known result*: "supplied for review" became "supplied for check". The two comments on the issue change nothing in the statement. |
| 2 | The preprint uses other definitions than the problem | Refuted. arXiv:2612.09288v1 §2 defines the odometer as the supremum over finite legal plays and shows that parallel rounds recover it "even when infinitely many sites were initially unstable". Theorem 1.1 and the first question of §9 use the same rule and inputs. |
| 3 | A look-alike or invisible character changes a symbol | Refuted. The 45 distinct non-ASCII characters in all Arena files are ordinary mathematical or text symbols. There is no invisible or control character. |
| 4 | An imported instance, notation, macro or `open` changes the meaning of `Questions.lean` | Refuted. The file imports only `Mathlib.Computability.PartrecCode` and opens nothing. The project declares no notation, macro, syntax or global attribute besides `@[simp]`, `@[inline]` and `@[expose]`. Its five instances are in files that `Questions.lean` does not import. T4 prints the statement with every instance: all are Mathlib's. |
| 5 | Truncated subtraction creates or destroys grains | Refuted by T1 `after_exact` and `mass`. |
| 6 | The update is sequential, or a site fires more than once per round | Refuted. All reads in `after` use the old heights; `fires` is 0 or 1. T7 compares 120 random cases with a separate simulator. |
| 7 | Negative coordinates, or the order of columns and rows, are wrong | Refuted by T3 (11 closed examples) and T7. Swapping rows and columns would not matter anyway: the rule is symmetric. |
| 8 | Repeated sites, zero amounts, ragged tables or P = 0 break something | Refuted. Repeated amounts are added, zeros have no effect, missing entries read 0. P = 0 and Q = 0 lie outside the problem, and the theorem excludes them openly. |
| 9 | Unstable tables are silently excluded or reduced modulo 4 | Refuted. No height hypothesis occurs in `PC90336`. Internally the raw heights are kept, and `pc_reduction` (`Torus.lean:527`) proves that replacing the table by its stabilized form does not change the answer. T1 `unstable_but_finite` and `fours_explode` are unstable tables with opposite answers. |
| 10 | The algorithm depends on the input (wrong order of quantifiers) | Refuted. `∃ d … ∀ z`. T5 restates it with one program before all inputs. |
| 11 | `Computable` is trivially true here | Refuted by T6: with the same instances, some function `Request → Bool` is *not* `Computable`. |
| 12 | `Computable` refers to an odd coding of the input | Refuted by T5 `code_eq`: the code is the explicit integer built from P, Q, the table and the list with the usual pairing function. |
| 13 | Classical logic makes the claim weaker than "there is an algorithm" | Refuted; see section 4.3. |
| 14 | The predicate is vacuous, always true or always false | Refuted by T1, which works out five inputs from the definitions: three finite and two exploding. |
| 15 | The output bit is inverted | Refuted. `true` means finite; `false` means infinite at every site. (`Questions.lupercio` uses the opposite bit, as documented.) |
| 16 | The two extra clauses hide an extra assumption, or weaken the first | Refuted by T5 `first_clause_suffices`: the first clause alone is equivalent to all three. |
| 17 | My own equivalence proof is circular | Refuted. The dependency walk in T5 shows that `official_iff` does not use the decision theorem. |
| 18 | `sorry`, a new axiom, `native_decide`, `implemented_by`, `unsafe`, `opaque`, `extern`, a kernel option or metaprogramming hides a hole | Refuted. None occurs in the import closure of `Arena.Answers` (section 4.5). The only metaprograms are the stand-alone audit files `FinalChecks.lean` and `Dependencies.lean`, which nothing imports. The dependency walk in T4 agrees. It finds the three standard axioms and no unsafe or partial constant. |
| 19 | An unproved external theorem, such as Lupercio's Theorem 1.1, enters as a hypothesis | Refuted. `pc90336` has no hypotheses, and the dichotomy it needs is proved in `Dynamics.lean` and `Torus.lean`. |
| 20 | The environment was tampered with, so that `#print axioms` lies | Refuted for the 18 modules replayed in T9, which include the statement and the main theorem. No Arena file contains metaprogramming that could bypass the kernel. The replay of all 555 modules is the parent agent's step 10, which was still running when I finished. |
| 21 | A modified Mathlib or toolchain | Refuted. The nine pinned commits are ancestors of the official default branches, and the toolchain archive has the SHA-256 that GitHub publishes for the release. |
| 22 | The archive I read is not the published one | Refuted. The four files match the MD5 values of Zenodo record 25506133, and the `src` and `clean` trees are identical. |
| 23 | The program gives wrong answers in practice | Not observed. T7 compares `decidePC` with direct simulation; T8 checks the two examples of Lupercio's §9. |

## 6. Tests and real output

All test files are in `the auditor's scratch folder`, outside the source tree. They were run with `lake env lean <file>` against the parent agent's clean build (2873 jobs, exit 0, no warnings). Raw outputs are in the subfolder `out`. The code and outputs below were copied from those files by a script. "[…]" marks a cut.

| File | What it does | Imports from the project | Result |
|---|---|---|---|
| `T1_Dynamics.lean` | exact subtraction, mass balance, meaning of `finiteAt`, five worked inputs | `Arena.Questions` only | exit 0 |
| `T2_LegalFirings.lean` | own definition of legal firing sequences; same supremum as the rounds, for every pile | `Arena.Questions` only | exit 0 |
| `T3_Encoding.lean` | every instance is a `Request` and conversely; general lattices; 11 closed examples | `Arena.Questions` only | exit 0 |
| `T4_Meta.lean`, `T4b_Impl.lean` | axioms, fully explicit statement, dependency walk | `Arena.Answers` | exit 0 |
| `T5_Official.lean` | independent transcription of the problem and proof that it is equivalent to `PC90336` | `Arena.Answers` | exit 0 |
| `T6_Computable.lean` | `Computable` is a real restriction on functions `Request → Bool` | `Arena.Questions` only | exit 0 |
| `T7_Differential.lean` | 120 random inputs: rounds in Lean against a separate Python simulator | `Arena.Questions` only | exit 0 |
| `T7b_Eval_0/1/2.lean` | 75 inputs: `decidePC` executed against a direct simulation | `Arena.Answers` | exit 0; 74 agree, 1 not run |
| `T7c_Large.lean` | why that input was not run | `Arena.Answers` | exit 0 |
| `T8_Release.lean` | the two examples of Lupercio's §9, read back in the vocabulary of the question file | `Arena.PaperExamples` | exit 0 |
| `T9_Replay.lean`, `T9b_Replay.lean` | kernel replay of 18 modules, among them all those cited in section 3 | those 18 | exit 0 |

### 6.1 T5: the problem written again, and the equivalence

The quoted phrases are from the issue.

```lean
/-- "positive integers P,Q, a P×Q table of nonnegative integers ..., and a finite
list of sites with nonnegative integer additions." -/
structure Input where
  P : Nat
  Q : Nat
  P_pos : 0 < P
  Q_pos : 0 < Q
  table : Fin P → Fin Q → Nat
  adds : List (Site × Nat)

theorem res_lt (x : Int) {p : Nat} (hp : 0 < p) : (x % (p:Int)).toNat < p   -- proof omitted here

/-- "defining b(x,y) by repetition on ℤ²" -/
def Input.b (I : Input) (z : Site) : Nat :=
  I.table ⟨_,res_lt z.1 I.P_pos⟩ ⟨_,res_lt z.2 I.Q_pos⟩

/-- "additions σ, extended by zero elsewhere" -/
def Input.σ (I : Input) (z : Site) : Nat := ((I.adds.filter fun p => p.1 = z).map Prod.snd).sum

/-- "Start with H = b + σ." -/
def Input.H (I : Input) (z : Site) : Nat := I.b z + I.σ z

/-- "its four axial neighbours" -/
def nbrs (z : Site) : List Site := [(z.1+1,z.2),(z.1-1,z.2),(z.1,z.2+1),(z.1,z.2-1)]

/-- "In each parallel round every site with at least four grains sends one grain to
each of its four axial neighbours, once in that round. There is no sink or boundary." -/
def round (h : Site → Nat) (z : Site) : Nat :=
  (if 4 ≤ h z then h z - 4 else h z) + ((nbrs z).filter fun w => 4 ≤ h w).length

def pile (h : Site → Nat) : Nat → Site → Nat
  | 0 => h
  | t+1 => round (pile h t)

/-- Number of firings at z during the first t rounds. -/
def firings (h : Site → Nat) (z : Site) : Nat → Nat
  | 0 => 0
  | t+1 => firings h z t + if 4 ≤ pile h t z then 1 else 0

/-- "the limiting number of firings at z" is the natural number n; u(z) < ∞ iff some n exists. -/
def Limit (h : Site → Nat) (z : Site) (n : Nat) : Prop := ∃ T, ∀ t, T ≤ t → firings h z t = n
def Fin' (h : Site → Nat) (z : Site) : Prop := ∃ n, Limit h z n

/-- The finite data as one natural number, spelled out. -/
def encInt : Int → Nat
  | .ofNat n => 2*n
  | .negSucc n => 2*n+1
def encList {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | a :: l => Nat.pair (f a) (encList f l) + 1
def Input.rows (I : Input) : List (List Nat) := List.ofFn fun i => List.ofFn fun j => I.table i j
def Input.code (I : Input) : Nat :=
  Nat.pair (Nat.pair I.P (Nat.pair I.Q (encList (encList id) I.rows)))
    (encList (fun p : Site × Nat => Nat.pair (Nat.pair (encInt p.1.1) (encInt p.1.2)) p.2) I.adds)

/-- "Does there exist one algorithm that halts on every input and decides whether u(0) < ∞?"
One program c, fixed before the input; on every input it halts, with output 1 if u(0) < ∞
and output 0 otherwise. -/
def Decided : Prop := ∃ c : Nat.Partrec.Code, ∀ I : Input,
  (c.eval I.code).Dom ∧ (1 ∈ c.eval I.code ↔ Fin' I.H (0,0)) ∧ (0 ∈ c.eval I.code ↔ ¬ Fin' I.H (0,0))
```

Main results of the file:

```lean
theorem official_iff : Decided ↔ PC90336
theorem official : Decided := official_iff.mpr pc90336
theorem first_clause_suffices :
    PC90336 ↔ ∃ d : Request → Bool, Computable d ∧ ∀ z, 0 < z.1.1 → 0 < z.1.2.1 →
      (d z = true ↔ finiteAt (initial z) (0,0))
theorem development_legal_sequences (h : Site → Nat) (x : Site) (k : Nat) :
    (∃ w, Arena.Legal h w ∧ k ≤ Arena.visits w x) ↔ ∃ t, k ≤ (rounds h t).2 x
```

Output. The last part walks through everything each theorem depends on and lists the decision results it finds. `official_iff` uses none, and only 10 basic modules (definitions, dynamics and the reduction of the periodic table):

```text
'Official.development_legal_sequences' depends on axioms: [propext, Classical.choice, Quot.sound]
'Official.first_clause_suffices' depends on axioms: [propext, Classical.choice, Quot.sound]
'Official.official_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Official.official' depends on axioms: [propext, Classical.choice, Quot.sound]
'Official.recursive_set' depends on axioms: [propext, Classical.choice, Quot.sound]
Official.official_iff: 5567 constants; decision results used: #[]; Arena modules: 10
   #[Arena.Capacity, Arena.Core, Arena.Dynamics, Arena.Input, Arena.Lists, Arena.PaperInput, Arena.Questions, Arena.Rounds, Arena.Torus, Arena.TorusEffective]
Official.extra_clauses: 2207 constants; decision results used: #[]; Arena modules: 10
   #[Arena.Capacity, Arena.Core, Arena.Dynamics, Arena.Input, Arena.Lists, Arena.PaperInput, Arena.Questions, Arena.Rounds, Arena.Torus, Arena.TorusEffective]
Official.first_clause_suffices: 4596 constants; decision results used: #[]; Arena modules: 10
   #[Arena.Capacity, Arena.Core, Arena.Dynamics, Arena.Input, Arena.Lists, Arena.PaperInput, Arena.Questions, Arena.Rounds, Arena.Torus, Arena.TorusEffective]
Official.development_legal_sequences: 2172 constants; decision results used: #[]; Arena modules: 5
   #[Arena.Core, Arena.Questions, Arena.Rounds, Arena.Torus, Arena.Words]
Official.official: 17181 constants; decision results used: #[Arena.Questions.pc90336, Arena.Questions.decidePC, Arena.Questions.pc_correct, Arena.lupercio, Arena.levine, Arena.Runtime.pc]; Arena modules: 510
```

### 6.2 T4: axioms and the explicit statement

Output, shortened. The fully explicit form shows no hidden parameter and only Mathlib's instances:

```text
pc90336 : PC90336
[…]
'Arena.Questions.PC90336' depends on axioms: [propext, Classical.choice, Quot.sound]
'Arena.Questions.pc90336' depends on axioms: [propext, Classical.choice, Quot.sound]
'Arena.Questions.pc_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
'Arena.Questions.decidePC_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
'Arena.Questions.decidePC' depends on axioms: [propext, Classical.choice, Quot.sound]
'Arena.Questions.machines' depends on axioms: [propext, Classical.choice, Quot.sound]
def Arena.Questions.PC90336 : Prop :=
∃ d,
  And
    (@Computable Request Bool
      (@Primcodable.prod Rectangle (List (Prod Point Nat))
        (@Primcodable.prod Nat (Prod Nat (List (List Nat))) (@Primcodable.ofDenumerable Nat Denumerable.nat)
          (@Primcodable.prod Nat (List (List Nat)) (@Primcodable.ofDenumerable Nat Denumerable.nat)
            (@Primcodable.list (List Nat) (@Primcodable.list Nat (@Primcodable.ofDenumerable Nat Denumerable.nat)))))
        (@Primcodable.list (Prod Point Nat)
          (@Primcodable.prod Point Nat
            (@Primcodable.prod Int Int (@Primcodable.ofDenumerable Int Denumerable.int)
              (@Primcodable.ofDenumerable Int Denumerable.int))
            (@Primcodable.ofDenumerable Nat Denumerable.nat))))
      Primcodable.bool d)
    (∀ (z : Request),
      @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))
          (@Prod.fst Nat (Prod Nat (List (List Nat))) (@Prod.fst Rectangle (List (Prod Point Nat)) z)) →
        @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))
            (@Prod.fst Nat (List (List Nat))
              (@Prod.snd Nat (Prod Nat (List (List Nat))) (@Prod.fst Rectangle (List (Prod Point Nat)) z))) →
          And
            (Iff (@Eq Bool (d z) true)
              (finiteAt (initial z)
                (@Prod.mk Int Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))
                  (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))))))
            (And
              (Iff (@Eq Bool (d z) true)
                (∃ B, ∀ (x : Point) (t : Nat), @LE.le Nat instLENat (@Prod.snd Grid Grid (rounds (initial z) t) x) B))
              (Iff (@Eq Bool (d z) false) (∀ (x : Point), infiniteAt (initial z) x))))
== Arena.Questions.PC90336: 4202 constants in the transitive closure
   by package: [(Batteries, 16), (Init, 3456), (Mathlib, 716), (Arena, 14)]
   axioms: #[Quot.sound, Classical.choice, propext]
   opaque constants: #[Lean.opaqueId, String.Internal.append]
   unsafe/partial constants: #[]
   names not found: #[]
   Arena constants with implemented_by/extern: #[]
   Arena constants: 14
[… the 14 names, all from Arena.Questions …]
== Arena.Questions.pc90336: 16877 constants in the transitive closure
   by package: [(Batteries, 23), (Init, 5038), (Mathlib, 1385), (Arena, 10431)]
   axioms: #[Quot.sound, Classical.choice, propext]
   opaque constants: #[Lean.opaqueId, String.Internal.append]
   unsafe/partial constants: #[]
   names not found: #[]
   Arena constants with implemented_by/extern: #[Arena.Runtime.Term.ctorIdx, Arena.Alt.Dir.ctorIdx]
   Arena constants: 10431
[…]
```

- The only opaque constants are two from Lean's core library.
- The two entries under `implemented_by` are helper functions that Lean generates for two inductive types (`ctorIdx._impl`). They have no declaration in the source and play no part in the kernel's check of a proof (T4b).

The clean build log (`09-build.log`) contains 322 `#print axioms` results. None names any other axiom. The line for the main theorem reads:

```text
info: Arena/Answers.lean:79:0: 'Arena.Questions.pc90336' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 6.3 T1: both answers occur

```lean
/-- `n` is the limiting number of firings at `x`. -/
def LimitIs (H : Grid) (x : Point) (n : Nat) : Prop := ∃ T, ∀ t, T ≤ t → (rounds H t).2 x = n

theorem finiteAt_iff_limit (H : Grid) (x : Point) : finiteAt H x ↔ ∃ n, LimitIs H x n

/-- The example in the problem text: every fourth row at height three, the
other rows empty, one grain added at the origin. -/
def rowInput : Request := ((1,4,[[3,0,0,0]]),[((0,0),1)])

/-- Whole row fires exactly once each; no other site ever fires.  Hence
infinitely many distinct sites fire, and the required answer is "finite". -/
theorem row_exact (x : Point) :
    LimitIs (initial rowInput) x (if x.2 = 0 then 1 else 0)

theorem both_answers :
    (∃ z : Request, 0 < z.1.1 ∧ 0 < z.1.2.1 ∧ finiteAt (initial z) (0,0)) ∧
    (∃ z : Request, 0 < z.1.1 ∧ 0 < z.1.2.1 ∧ ¬ finiteAt (initial z) (0,0))
```

The other worked inputs are: constant height 4 with no additions, which explodes (`fours_explode`); one grain on constant height 3, which makes every site fire infinitely often (`spark_explodes`); and the unstable table with rows 5 and 1, which is finite (`unstable_but_finite`).

```text
'Audit.finiteAt_iff_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Audit.unstable_but_finite' depends on axioms: [propext, Classical.choice, Quot.sound]
'Audit.row_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'Audit.fours_explode' depends on axioms: [propext, Classical.choice, Quot.sound]
'Audit.spark_explodes' depends on axioms: [propext, Classical.choice, Quot.sound]
'Audit.both_answers' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 6.4 T2: rounds and finite legal sequences

```lean
/-- `y` is one of the four axial neighbours of `x`. -/
def Near (x y : Point) : Prop :=
  y = (x.1+1,x.2) ∨ y = (x.1-1,x.2) ∨ y = (x.1,x.2+1) ∨ y = (x.1,x.2-1)

/-- One individual firing at `x`: it loses four grains, each axial neighbour gains one. -/
def fireOne (h : Grid) (x : Point) : Grid := fun y =>
  if y = x then h y - 4 else if Near x y then h y + 1 else h y

/-- `Play H w K`: from `H` the sites of `w` fire one at a time in this order, each
having at least four grains at its turn.  `K` is the resulting pile. -/
inductive Play (H : Grid) : List Point → Grid → Prop
  | start : Play H [] H
  | fire {w : List Point} {K : Grid} {x : Point} :
      Play H w K → 4 ≤ K x → Play H (w ++ [x]) (fireOne K x)

/-- The two readings of the odometer have the same finite lower bounds, at every site. -/
theorem same_supremum (H : Grid) (x : Point) (k : Nat) :
    (∃ t, k ≤ (rounds H t).2 x) ↔ ∃ w K, Play H w K ∧ k ≤ w.count x

/-- `finiteAt` = finiteness of the supremum over finite legal sequences. -/
theorem finiteAt_iff_plays (H : Grid) (x : Point) :
    finiteAt H x ↔ ∃ B : Nat, ∀ w K, Play H w K → w.count x ≤ B
```

```text
'AuditWords.same_supremum' depends on axioms: [propext, Classical.choice, Quot.sound]
'AuditWords.finiteAt_iff_plays' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 6.5 T3: the encoding misses nothing and adds nothing

```lean
/-- COVERAGE. Every instance of the problem is a `Request` with the same P, Q
and the same initial pile H = b + σ at every site of the plane. -/
theorem every_instance (d : Data) :
    ∃ z : Request, z.1.1 = d.P ∧ z.1.2.1 = d.Q ∧ ∀ x : Point, initial z x = d.b x + d.σ x

/-- NO JUNK. Every request with positive periods is an instance of the problem. -/
theorem every_request (z : Request) (hP : 0 < z.1.1) (hQ : 0 < z.1.2.1) :
    ∃ d : Data, d.P = z.1.1 ∧ d.Q = z.1.2.1 ∧ ∀ x : Point, initial z x = d.b x + d.σ x

/-- "Any full-rank period lattice contains axis periods": a background invariant
under two independent vectors a, c is `tiled` of a table with positive periods. -/
theorem every_lattice (b : Point → Nat) (a c : Point) (full : a.1 * c.2 - a.2 * c.1 ≠ 0)
    (pa : ∀ x : Point, b (x.1 + a.1, x.2 + a.2) = b x)
    (pc : ∀ x : Point, b (x.1 + c.1, x.2 + c.2) = b x) :
    ∃ r : Rectangle, 0 < r.1 ∧ 0 < r.2.1 ∧ tiled r = b
```

`Data` is a table `Fin P → Fin Q → Nat` with positive P and Q, together with a function σ that vanishes outside a finite list of sites.

```text
'AuditEncoding.every_instance' depends on axioms: [propext, Classical.choice, Quot.sound]
'AuditEncoding.every_request' depends on axioms: [propext, Classical.choice, Quot.sound]
'AuditEncoding.every_lattice' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 6.6 T6: `Computable` excludes something

```lean
theorem some_request_function_not_computable : ∃ g : Request → Bool, ¬ Computable g
```

```text
'AuditComputable.some_request_function_not_computable' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 6.7 T7: execution

**Rounds.** Heights and counts on a 3×3 window after up to 4 rounds, for 120 random inputs (seed 90336) with negative coordinates, repeated sites, missing entries and extra entries:

```text
120 random requests compared, 1125 firings in the windows
```

To check that this test can fail, I altered the definitions in five ways and repeated it. Every change was caught:

| Change | Failing comparisons out of 120 |
|---|---|
| threshold 5 instead of 4 | 57 |
| rows and columns exchanged | 100 |
| a firing site loses 3 grains instead of 4 | 91 |
| only the first of several additions at one site counts | 7 |
| one neighbour replaced by another | 61 |

**The program `decidePC`.** 75 inputs with P·Q ≤ 4 (seed 2612, the first six chosen by hand), compared with a direct simulation of 40 rounds. The simulation calls an input finite when the origin does not fire in the last 20 rounds. That is a heuristic, so this test could expose an error but proves nothing.

```text
0.0 agree classify answer=true u40=1
0.1 agree quick answer=true u40=0
0.2 agree reduce answer=false u40=40
0.3 agree quick answer=false u40=20
0.4 agree classify answer=true u40=3
0.5 agree quick answer=true u40=1
0.6 agree quick answer=true u40=0
0.7 agree quick answer=true u40=0
0.8 agree quick answer=false u40=19
0.9 agree reduce answer=false u40=20
[… 75 lines in all; the remaining ones have the same form …]
2.10 SKIP large-enumeration sim=false u40=7

counts over the 75 lines:
 33  agree reduce answer=false
 28  agree quick answer=true
  8  agree classify answer=true
  5  agree quick answer=false
  1  SKIP large-enumeration sim=false
```

- The first line of batch 0 is the example from the problem text (every fourth row at height three, one grain): `0.0 agree classify answer=true u40=1`.
- The part of the program that answered was the periodic reduction (`reduce`, 33 inputs), a quick exit (`quick`, 33) or a simple classification (`classify`, 8). **The certificate searches, which are the hard part of the theorem, were not exercised.** For them the evidence is the proof.

The input that was not run is `((2,2,[[5,1],[2,1]]),[((-1,1),2),((1,-1),0)])`. T7c shows that the table settles to `[[3,3],[0,3]]`, that the early tests give no answer, and that the next test lists 256⁴ tables. The entry `(255, 4)` stands for values 0 to 255 at 4 sites. My first evaluation of this input ended with `INTERNAL PANIC: out of memory`; the raw file of that run was overwritten by the later run.

```text
(some (1, 1, [[3, 3], [0, 3]]), some (none, none))
(255, 4)
'size' depends on axioms: [propext]
```

### 6.8 T8: the preprint's own examples

For the six-site table with columns (3,2,3) and (3,3,0), the preprint says that one grain at (1,0) makes infinitely many sites fire once each, and that two grains make every site fire infinitely often. The release proves the matching answers of `decidePC`, and T8 translates them back:

```lean
theorem lupercio_examples :
    finiteAt (initial ((2,3,[[3,2,3],[3,3,0]]),[((1,0),1)])) (0,0) ∧
    ∀ x, infiniteAt (initial ((2,3,[[3,2,3],[3,3,0]]),[((1,0),2)])) x
```

```text
Arena.Six.original_answers : Arena.Questions.decideLevine Arena.Six.rectangle = true ∧
  Arena.Questions.decidePC (Arena.Six.rectangle, [((1, 0), 1)]) = true ∧
    Arena.Questions.decidePC (Arena.Six.rectangle, [((1, 0), 2)]) = false
def Arena.Six.rectangle : Arena.Questions.Rectangle :=
(2, 3, [[3, 2, 3], [3, 3, 0]])
'Arena.Six.original_answers' depends on axioms: [propext, Classical.choice, Quot.sound]
'lupercio_examples' depends on axioms: [propext, Classical.choice, Quot.sound]
```

My own simulation of 100 rounds agrees:

```text
1 grain(s) at (1,0): (round, u(0,0), u(1,0), max u) = [(20, 1, 1, 1), (40, 1, 1, 1), (60, 1, 1, 1), (80, 1, 1, 1), (100, 1, 1, 1)]
2 grain(s) at (1,0): (round, u(0,0), u(1,0), max u) = [(20, 4, 4, 4), (40, 8, 8, 8), (60, 11, 11, 11), (80, 14, 14, 14), (100, 18, 18, 18)]
```

### 6.9 T9: kernel replay

Lean's module checker replayed 18 modules against their imports. They include `Arena.Questions`, `Arena.Answers` and every other module cited in section 3:

```text
kernel accepted Arena.Questions
kernel accepted Arena.Answers
kernel accepted Arena.Core
kernel accepted Arena.Dynamics
kernel accepted Arena.Words
kernel accepted Arena.WordsFair
kernel accepted Arena.Rounds
kernel accepted Arena.Torus
kernel accepted Arena.TorusEffective
kernel accepted Arena.PaperInput
kernel accepted Arena.FiniteSearch
kernel accepted Arena.FiniteMachine
kernel accepted Arena.Lupercio
kernel accepted Arena.Original
kernel accepted Arena.RunSearch
kernel accepted Arena.RunPins
kernel accepted Arena.RunDecision
kernel accepted Arena.Runtime
```

## 7. What still has to be trusted

1. **The Lean 4.37.0 kernel.** Every check here uses it. No independent kernel was run.
2. **Three standard axioms:** `propext`, `Classical.choice`, `Quot.sound`.
3. **Mathlib's compiled files.** The clean build took them from Mathlib's official cache instead of compiling them again. The parent agent's step `14-fresh` (`leanchecker --fresh`) is meant to recheck them from an empty environment. It had not run when this report was written.
4. **Mathlib's definition of computability.** I read it at the pinned commit. It is the standard definition of partial recursive functions.
5. **Church's thesis,** to read "algorithm" as "partial recursive function". The problem needs the same reading.
6. **The match between English and Lean,** now reduced to the definitions in section 6.1.
7. **The compiler and interpreter,** but only for the execution tests T7 and T7b. No proof depends on them.
8. **The auditor.** I am an AI agent. The paper (section 28.2) says that the same model, Claude Opus 5.6, made its final comparison with the formalization. My judgement is therefore not independent of the project's own tools. The parts that do not depend on my judgement are the machine-checked files.

## 8. Paper and correspondence index

PC-90336 corresponds to **Theorem B** of the paper (`sources/paper.txt:150-158`), proved in its section 24.2 (`paper.txt:3770-3817`).

| Paper statement | Lean | Entry in `CORRESPONDENCE.md` |
|---|---|---|
| Theorem B, first sentence: a total computable Boolean function decides `u_{a+A}(0) < ∞` | `Arena.Questions.pc90336`, `decidePC`, `decidePC_comp`, `pc_correct` (first clause); internally `Arena.Runtime.pc_computable`, `Arena.Runtime.pc_correct` | "Theorem B · Specified nonnegative input, finite at zero" (lines 36-43) |
| Theorem B, one finite bound for all sites and times | `pc_correct` (second clause), `Arena.Torus.pc_uniform` | same group |
| Theorem B, otherwise every site topples infinitely often | `pc_correct` (third clause), `Arena.propagates` | same group; "Lemma 2.3" (line 93) |
| Theorem B, infinite activity at a supplied site is decidable | `Arena.Questions.lupercio`, `site_correct`, `machines` | "Theorem B · Complementary site question and uniform programs" (line 45) |
| Section 2, input format and coverage | `Arena.Questions.start_eq`, `covers`; `Arena.Runtime.pcBasis_correct` | "Section 2 · Public encoding and coverage" (line 67) |
| Lemma 2.1, rounds, words, fair executions | `Arena.Questions.rounds_eq`, `Arena.words_iff_count` | "Lemma 2.1 · Parallel rounds, words and fairness" (line 80) |
| Lemma 2.3, least action, propagation, a zero | `Arena.least_action`, `Arena.levine_dichotomy` | "Lemma 2.3" (line 93) |
| Proposition 2.4, initially unstable tables | `Arena.Torus.pc_reduction`, `Arena.Torus.pc_uniform` | "Proposition 2.4" (line 101) |

Appendix A of the paper names the right declaration: `Thm. B`, module `Answers`, `Questions.pc90336` (`sections/correspondence.tex:26`). In `paper.txt` that row looks shifted, but only because of the PDF text extraction.

### What the paper says about PC-90336, and what Lean certifies

| Paper | Certified by the Lean statement? |
|---|---|
| "Theorem B answers precisely the Physics Commons question." (`paper.txt:213`) | The mathematics, yes. That the formal statement *is* the posted question is a reading, which no proof of `pc90336` can certify by itself. This audit supports it, and T5 reduces it to checking a short literal transcription. |
| "The answer to the first question of §9 at any specified site is the negation of (1.2)." (`paper.txt:213-214`) | Yes: `Questions.lupercio` and `site_correct`. |
| "This agrees with the supremum over finite legal histories and with the counts in any fair execution" (`paper.txt:130-131`) | Yes, but by other declarations (`word_threshold_iff_count`, `History.fair_iff_cofinal`), not by `pc90336`. |
| "Our contribution here is the uniform decision. The bound in the affirmative case is part of the earlier dichotomy." (`paper.txt:214-215`) | A credit statement. Lean proves both parts and says nothing about who proved them first. |
| "We found no proof of either decision in full generality in the sources reviewed through 21 December 2026." (`paper.txt:244-245`) | No. It is a statement about a literature search. |
| "No useful time bound for those searches is inferred here." (`paper.txt:3825-3826`) | Consistent: `Computable` carries no time bound. |
| "We do not allow grain removals or signed initial heights." (`paper.txt:216`) | Consistent: the input type has only natural numbers. |

I found no sentence in the paper that claims more about PC-90336 than the Lean development proves, apart from these non-mathematical statements. The paper itself says that checking the theorems "does not by itself validate … an interpretation of a source question or any priority claim" (`paper.txt:4148-4149`), and that the work "has not undergone peer review" (`paper.txt:4190`).

## 9. Wording for the submission

**Safe to say**

- "Whole problem", "full solution, affirmative: pointwise stabilization is decidable."
- "`Arena.Questions.pc90336` proves that one total computable function decides, for every pair of positive periods, every table of nonnegative integers (stable or not) and every finite list of nonnegative additions, whether u(0) < ∞."
- "Correct in both directions. In the finite case one bound holds for all sites and rounds; otherwise every site fires infinitely often."
- "The theorem has no hypotheses. It does not assume Lupercio's Theorem 1.1 or any other unproved result. Its axioms are Lean's standard three: `propext`, `Classical.choice`, `Quot.sound`."
- "The agreement between parallel rounds and finite legal sequences is also proved (`Arena.Questions.rounds_eq` with `Arena.word_threshold_iff_count`)."
- "Checked with Lean 4.37.0 and Mathlib `b19a33db`."

It also helps to quote the posted question next to the Lean statement. According to the site data, the automatic check of the earlier submission #3359 could not load the problem entry, so it could not compare the wording.

**Avoid**

- "Peer reviewed", "expert verified", "independently verified by humans". None of these is true yet. This audit was made by an AI agent.
- "Verified by an independent kernel". Every replay uses the same Lean 4.37.0 kernel.
- Any running time, or "practical algorithm". `Computable` gives termination only, and the general search can be out of reach even for small tables.
- "Lean certifies that this is the posted problem", or that the result is new or first. Lean certifies neither.
- Any claim about removals or signed heights, non-periodic backgrounds, other graphs, Lupercio's Conjecture 9.4, the timetables of his Remark 9.2, or a formula for the odometer. The theorem covers none of these.

**Two sentences to tighten in the draft `repo/theorem-map.md`**

1. Row "Equivalently, the supremum over finite legal sequences". The draft cites `Arena.all_positive_iff` and `Runtime.site_correct`. These are correct, but they go through the internal counter and the internal input format, not through `rounds` of the question file. The direct citation is `Arena.word_threshold_iff_count` (`Words.lean:209`) with `Arena.Questions.rounds_eq` (`Rounds.lean:31`).
2. Step 4, "`Arena.lupercio` proves that the search is total and computable." It proves this for *a* certificate search, not for the compiled program `Runtime.pc`. `Runtime.Verifier.effective` (`RunDecision.lean:61`) then transfers computability, because the two functions agree on every input. Suggested text: "`Arena.lupercio` proves that a certificate search is total, computable and correct. The executable `Runtime.pc` is proved correct separately (`raw_correct`), so it is the same function and is computable too (`effective`)."

## 10. What was and was not executed

**Executed by me**

- All test files in section 6, on 24 December 2026 between 01:17 and 01:23 UTC, on Windows 11.
- The searches of the source tree, the comparison of the site data with the issue, and the checks of the archive, the pinned commits and the toolchain.
- The five altered versions of the definitions. These ran before the build was ready, on lines 12-48 of `Questions.lean` copied verbatim.

**Not executed by me**

- The build. The parent agent ran it: `lake --wfail --no-cache --fail-fast build Arena`, exit 0, 936.5 s, all 555 Arena modules.
- The replay of all 555 modules and the replay from an empty environment (the parent's steps `10-verify` and `14-fresh`). Step 10 was running and step 14 had not started when I finished. Take their results from the parent's logs, not from this report.
- `decidePC` on any input that needs the certificate searches.
- Any check with another kernel, or by a human.

**Failed attempts and side effects**

- **I caused the first failure of the parent's step `10-verify`.** I started three test files at once at 01:17 UTC. Together they used up the machine's memory. The step stopped at 01:17:11 with `failed to allocate 308840 bytes`, and my three runs stopped with the same kind of error. No proof was rejected. The log is kept as `logs/10-verify.attempt1.log`. Afterwards I ran one process at a time.
- The first run of the evaluation test exhausted memory again on the 2×2 input described above. Afterwards the programs I had seen running were still running, and Windows had logged no error. Later runs had a hard memory limit.
- The first version of T5 had errors in my own proofs and used a Mathlib module that is not part of the pinned download. The version listed here compiles without errors or warnings.
