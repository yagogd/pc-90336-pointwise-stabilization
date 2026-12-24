import Arena.Answers
import Arena.Threshold
import Arena.WorkDecision
import Arena.WorkRobustDecision

/-! Least explosive mass in the same coordinates and parallel-clock
convention as the two main questions. Zero denotes absence. -/
namespace Arena.Questions
open Torus

def criticalMass (a : Rectangle) : Nat := Runtime.threshold (indexTable a)

theorem criticalMass_comp : Computable criticalMass :=
  Runtime.threshold_computable.comp indexTable_pr.to_comp

theorem criticalMass_positive (a : Rectangle) :
    0 < criticalMass a ↔ decideLevine a = true :=
  (Runtime.threshold_positive _).trans (Runtime.levine_iff _).symm

theorem criticalMass_correct (a : Rectangle) (hp : 0 < a.1) (hq : 0 < a.2.1)
    (hs : ∀ x, tiled a x ≤ 3) :
    (criticalMass a = 0 ↔ ¬ ∃ m : Nat, 0 < m ∧ ∀ x, infiniteAt (atOrigin a m) x) ∧
    (∀ m : Nat, 0 < m → ((∀ x, infiniteAt (atOrigin a m) x) ↔
      0 < criticalMass a ∧ criticalMass a ≤ m)) := by
  constructor
  · rw [← (levine_correct a hp hq hs).1, ← criticalMass_positive]
    omega
  · intro m hm
    have threshold := Runtime.threshold_exact (indexTable a) m hm
    rw [wordExplodes_iff, stable_eq a hp hq hs] at threshold
    simp only [infinite_iff]
    exact threshold

theorem criticalMass_least (a : Rectangle) (hp : 0 < a.1) (hq : 0 < a.2.1)
    (hs : ∀ x, tiled a x ≤ 3) (hit : decideLevine a = true) :
    IsLeast {m : Nat | 0 < m ∧ ∀ x, infiniteAt (atOrigin a m) x} (criticalMass a) := by
  have pos := (criticalMass_positive a).mpr hit
  have ok := (criticalMass_correct a hp hq hs).2
  exact ⟨⟨pos,(ok _ pos).mpr ⟨pos,le_rfl⟩⟩,fun _ e => ((ok _ e.1).mp e.2).2⟩

open Encodable

theorem criticalMass_machine :
    ∃ c : Nat.Partrec.Code, ∀ a : Rectangle,
      (∃ t, Nat.Partrec.Code.evaln t c (encode a) = some (encode (criticalMass a))) ∧
      ∀ t y, Nat.Partrec.Code.evaln t c (encode a) = some y → y = encode (criticalMass a) := by
  have h := criticalMass_comp
  unfold Computable Partrec at h
  obtain ⟨c,hc⟩ := Nat.Partrec.Code.exists_code.mp h
  refine ⟨c,fun a => ?_⟩
  have he : c.eval (encode a) = Part.some (encode (criticalMass a)) := by
    rw [hc]
    simp only [Encodable.encodek]
    simp
  constructor
  · apply Nat.Partrec.Code.evaln_complete.mp
    simp [he]
  · intro t y hy
    have hm : y ∈ c.eval (encode a) := Nat.Partrec.Code.evaln_sound (k:=t) hy
    simpa [he] using hm

theorem robust_machine :
    ∃ c : Nat.Partrec.Code, ∀ a : Rectangle,
      (∃ t, Nat.Partrec.Code.evaln t c (encode a) = some (encode (decideRobust a))) ∧
      ∀ t y, Nat.Partrec.Code.evaln t c (encode a) = some y → y = encode (decideRobust a) :=
  bool_machine decideRobust_pr.to_comp

#print axioms criticalMass_comp
#print axioms criticalMass_correct
#print axioms criticalMass_least
#print axioms criticalMass_machine
#print axioms robust_machine

end Arena.Questions
