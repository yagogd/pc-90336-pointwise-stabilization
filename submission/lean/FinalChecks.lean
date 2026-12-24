import Lean
import Arena

/-! A stand-alone test. The key statements are restated using the physical
alphabet, arbitrary columns, physical deposits and legal words. No local
definition of "computable" is used. This file is outside the proof library. -/
namespace Arena.FinalChecks

example : ∃ f : (Nat × Nat × List (List Nat)) → Bool, Primrec f ∧
    ∀ a, f a = true ↔ ∃ m : Nat, 0 < m ∧ ∀ x : Int × Int, ∀ k : Nat,
      ∃ w : List (Int × Int), Legal (add (background a) (0,0) m) w ∧ k ≤ w.count x :=
  ⟨_,levine_primrec⟩

example : ∃ f : ((Nat × Nat × List (List Nat)) × List ((Int × Int) × Nat)) → Bool,
    Computable f ∧ ∀ z, f z = true ↔
      ¬ ∀ k : Nat, ∃ t : Nat, k ≤ count (deposit (Torus.raw z.1) z.2) t (0,0) :=
  lupercio

example : ∃ f : ((Nat × Nat × List (List Nat)) × List ((Int × Int) × Nat)) ×
    (Int × Int) → Bool, Computable f ∧ ∀ z, f z = true ↔
      ∀ a : Nat, 1 ≤ a → ∃ w : List (Int × Int),
        Legal (deposit (Torus.raw z.1.1) z.1.2) w ∧ a ≤ w.count z.2 :=
  lupercio_site

example (b : (Int × Int) → Nat) :
    (∀ x, b x ≤ 3) ∧ RankTwo b ↔ ∃ a : Input, background a = b := full_coverage b

example (b : (Int × Int) → Nat) :
    RankTwo b ↔ ∃ a : Input, Torus.raw a = b := Torus.raw_coverage b

example (b : (Int × Int) → Nat) :
    RankTwo b ↔ ∃ u, Torus.Skew.Presents u b := Torus.Skew.coverage b

example (σ : (Int × Int) → Nat) :
    (∃ S : List (Int × Int), ∀ x, σ x ≠ 0 → x ∈ S) ↔
      ∃ xs : List ((Int × Int) × Nat), deposit (fun _ => 0) xs = σ := deposit_coverage σ

end Arena.FinalChecks

#print axioms Arena.levine
#print axioms Arena.lupercio
#print axioms Arena.Questions.rounds_eq
#print axioms Arena.Questions.levine
#print axioms Arena.Questions.pc90336
#print axioms Arena.Questions.lupercio
#print axioms Arena.Questions.machines
#print axioms Arena.LowerCertificate.Figure.checked
#print axioms Arena.LevineFigure.explosion
#print axioms Arena.LevineFigure.figure_pc
#print axioms Arena.Six.original_answers
#print axioms Arena.levine_machine
#print axioms Arena.lupercio_machine
#print axioms Arena.lupercio_site_machine
#print axioms Arena.levine_basis_machine
#print axioms Arena.lupercio_basis_machine
#print axioms Arena.Runtime.decisions
#print axioms Arena.Runtime.machines
#print axioms Arena.Runtime.threshold_exact
#print axioms Arena.Runtime.threshold_computable
#print axioms Arena.Six.exact_one
#print axioms Arena.Six.pc_answers
#print axioms Arena.Six.first_mass

/- Fail the run on any additional axiom, including unfinished proofs.
Use module provenance to include private and generated declarations. -/
open Lean in
run_cmd do
  let env ← getEnv
  let allowed : List Name := [`propext,`Classical.choice,`Quot.sound]
  let mut count := 0
  let mut thms := 0
  let mut modules : NameSet := {}
  let mut skipped := 0
  for (n, ci) in env.constants do
    let some idx := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[idx.toNat]!
    unless (`Arena).isPrefixOf m do continue
    modules := modules.insert m
    count := count + 1
    if ci.isTheorem then thms := thms + 1
    if ci.isUnsafe || ci.isPartial then
      skipped := skipped + 1
      IO.println s!"Excluded from kernel replay by Lean policy: {n} in {m}"
    if let .axiomInfo _ := ci then
      throwError "Local axiom {n} in {m}"
    for ax in ← collectAxioms n do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} used by {n} in {m}"
  unless thms > 0 do throwError "No Arena theorems found"
  IO.println s!"Checked {count} local declarations, including {thms} theorems, in {modules.toList.length} modules with declarations."
  IO.println s!"Local unsafe or partial declarations: {skipped}"
  IO.println "Axiom check passed."

#print axioms Arena.Contrasts.separate
#print axioms Arena.Contrasts.together
#print axioms Arena.Contrasts.first_round
#print axioms Arena.Contrasts.alternating_criterion
#print axioms Arena.Contrasts.board_threshold
#print axioms Arena.Contrasts.reversed_threshold
#print axioms Arena.Questions.work_correct
#print axioms Arena.Questions.work_machine
#print axioms Arena.Questions.decideWork_comp
#print axioms Arena.Questions.decideRobust_pr
#print axioms Arena.Questions.robust_correct
#print axioms Arena.Work.robust_iff
#print axioms Arena.Work.direction_iff

namespace Arena.FinalChecks

example : ∃ f : Questions.Request → Bool, Computable f ∧
    ∀ z, 0 < z.1.1 → 0 < z.1.2.1 →
      (f z = true ↔ ∃ K : Nat, ∀ w, Legal (Questions.initial z) w → w.length ≤ K) :=
  ⟨_,Questions.decideWork_comp,fun z p q => (Questions.work_correct z p q).1⟩

example : ∃ f : Questions.Rectangle → Bool, Primrec f ∧
    ∀ a, 0 < a.1 → 0 < a.2.1 → (∀ x, Questions.tiled a x ≤ 3) →
      (f a = true ↔ ∀ m : Nat, 0 < m →
        ∃ K : Nat, ∀ w, Legal (Questions.atOrigin a m) w → w.length ≤ K) :=
  ⟨_,Questions.decideRobust_pr,fun a p q h => (Questions.robust_correct a p q h).1⟩

end Arena.FinalChecks

#print axioms Arena.Questions.criticalMass_comp
#print axioms Arena.Questions.criticalMass_positive
#print axioms Arena.Questions.criticalMass_correct
#print axioms Arena.Questions.criticalMass_least
#print axioms Arena.Questions.criticalMass_machine
#print axioms Arena.Questions.robust_machine

namespace Arena.FinalChecks

example : ∃ f : Questions.Rectangle → Nat, Computable f ∧
    ∀ a, 0 < a.1 → 0 < a.2.1 → (∀ x, Questions.tiled a x ≤ 3) →
      ∀ m : Nat, 0 < m →
        ((∀ x, Questions.infiniteAt (Questions.atOrigin a m) x) ↔ 0 < f a ∧ f a ≤ m) :=
  ⟨_,Questions.criticalMass_comp,fun a p q h => (Questions.criticalMass_correct a p q h).2⟩

end Arena.FinalChecks
