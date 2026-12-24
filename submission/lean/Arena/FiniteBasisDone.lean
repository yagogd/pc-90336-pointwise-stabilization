import Arena.Lupercio
import Arena.FiniteBasisValid
import Arena.FiniteBasisBridge

/-! The two decision theorems for arbitrary independent period vectors.
A Data table stores the basis and the physical representative-height pairs.
A Request additionally stores the separate, nonperiodic list of deposits.
Every certificate concerns the actual legal single-site moves. -/

namespace Arena

open Torus.Skew Encodable

theorem levine_basis :
    ∃ d : Data → Bool, Primrec d ∧ ∀ u b, Presents u b → Stable b →
      (d u = true ↔ ∃ m : Nat, 0 < m ∧ ∀ x : Site, ∀ k : Nat,
        ∃ w, Legal (add b O m) w ∧ k ≤ visits w x) :=
  levine_primrec_of_solver levine_primrec.1 levine_primrec.2

theorem levine_basis_checked :
    ∃ d : Data → Bool, Primrec d ∧ ∀ u, d u = true ↔ ExplosiveTable u := by
  refine ⟨fun u => validStable u && Alt.solve (rectify u),
    Primrec.and.comp validStable_pr (levine_primrec.1.comp rectify_pr),fun u => ?_⟩
  rw [Bool.and_eq_true,levine_primrec.2,explosiveTable_iff]

theorem levine_basis_machine :
    ∃ c : Nat.Partrec.Code, ∀ u : Data,
      ∃ r : Bool, (∃ t, Nat.Partrec.Code.evaln t c (encode u) = some (encode r)) ∧
        (∀ t y, Nat.Partrec.Code.evaln t c (encode u) = some y → y = encode r) ∧
        (r = true ↔ ∃ b, Presents u b ∧ Stable b ∧ ∃ m : Nat,
          0 < m ∧ ∀ x : Site, ∀ k : Nat, ∃ w, Legal (add b O m) w ∧ k ≤ visits w x) := by
  obtain ⟨d,hd,correct⟩ := levine_basis_checked
  obtain ⟨c,exec⟩ := Torus.bool_machine hd.to_comp
  exact ⟨c,fun u => ⟨d u,(exec u).1,(exec u).2,correct u⟩⟩

theorem lupercio_basis_checked :
    ∃ d : Request → Bool, Computable d ∧ ∀ z, d z = true ↔ Settles z :=
  Torus.Skew.pc_equiv.mp lupercio

theorem lupercio_basis :
    ∃ d : Request → Bool, Computable d ∧ ∀ z b, Presents z.1 b →
      (d z = true ↔ ∃ B, ∀ x w, Legal (deposit b z.2) w → visits w x ≤ B) ∧
      (d z = false ↔ ∀ x : Site, ∀ k : Nat,
        ∃ w, Legal (deposit b z.2) w ∧ k ≤ visits w x) := by
  obtain ⟨d,hd,ok⟩ := lupercio_basis_checked
  refine ⟨d,hd,fun z b h => ?_⟩
  have yes : d z = true ↔ ¬ InfiniteAt (deposit b z.2) O := by
    rw [ok,settles_iff]
    simp only [query,h.raw_eq,(presents_iff.mp h).1,true_and]
  constructor
  · have eq := Torus.pc_word_bound (rectify z.1) z.2
    rw [h.raw_eq] at eq
    exact yes.trans eq
  · rw [Bool.eq_false_iff,ne_eq,yes,not_not]
    exact (show InfiniteAt (deposit b z.2) O ↔ Explodes (deposit b z.2)
      from ⟨propagates,fun h => h O⟩).trans (wordExplodes_iff _).symm

theorem lupercio_basis_machine :
    ∃ c : Nat.Partrec.Code, ∀ z : Request,
      ∃ r : Bool, (∃ t, Nat.Partrec.Code.evaln t c (encode z) = some (encode r)) ∧
        (∀ t y, Nat.Partrec.Code.evaln t c (encode z) = some y → y = encode r) ∧
        ∀ b, Presents z.1 b →
          (r = true ↔ ∃ B, ∀ x w, Legal (deposit b z.2) w → visits w x ≤ B) ∧
          (r = false ↔ ∀ x : Site, ∀ k : Nat,
            ∃ w, Legal (deposit b z.2) w ∧ k ≤ visits w x) := by
  obtain ⟨d,hd,correct⟩ := lupercio_basis
  obtain ⟨c,exec⟩ := Torus.bool_machine hd
  exact ⟨c,fun z => ⟨d z,(exec z).1,(exec z).2,correct z⟩⟩

#print axioms levine_basis
#print axioms levine_basis_checked
#print axioms levine_basis_machine
#print axioms lupercio_basis
#print axioms lupercio_basis_checked
#print axioms lupercio_basis_machine

end Arena
