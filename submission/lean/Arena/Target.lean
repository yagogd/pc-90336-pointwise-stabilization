import Arena.Input
import Arena.Words
import Arena.Capacity
import Arena.Recursion

/-! The exact goal is a Proposition. No inhabitant is postulated here. -/
namespace Arena
open Encodable

def DecidesLevine (d : Input → Bool) : Prop :=
  ∀ a, d a = true ↔ WordExplosive (background a)

/-- OPEN TARGET. One total computable function on finite data, with no advice. -/
def LevineProblem : Prop := ∃ d : Input → Bool, Computable d ∧ DecidesLevine d

/-- An independent reading using physical words and the original quantifier order. -/
theorem target_expanded :
    LevineProblem ↔ ∃ d : Input → Bool, Computable d ∧ ∀ a,
      (d a = true ↔ ∃ m : Nat, 0 < m ∧ ∀ x : Site, ∀ k : Nat,
        ∃ w, Legal (add (background a) O m) w ∧ k ≤ visits w x) := Iff.rfl

theorem target_by_clock :
    LevineProblem ↔ ∃ d : Input → Bool, Computable d ∧
      ∀ a, d a = true ↔ Explosive (background a) := by
  simp only [LevineProblem, DecidesLevine, wordExplosive_iff]

theorem target_by_star :
    LevineProblem ↔ ∃ d : Input → Bool, Computable d ∧
      ∀ a, d a = true ↔ ∃ D, DropBound (background a) O D := by
  rw [target_by_clock]
  simp only [explosive_iff_drop (background_stable _)]

/-- Compiling any Mathlib-computable Boolean function gives a single code. Its evaluator
halts on every encoded input, and every observed output is the prescribed one. -/
theorem executable_code {d : Input → Bool} (hd : Computable d) :
    ∃ c : Nat.Partrec.Code, ∀ a : Input,
      (∃ t, Nat.Partrec.Code.evaln t c (encode a) = some (encode (d a))) ∧
      ∀ t y, Nat.Partrec.Code.evaln t c (encode a) = some y → y = encode (d a) := by
  unfold Computable Partrec at hd
  obtain ⟨c,hc⟩ := Nat.Partrec.Code.exists_code.mp hd
  refine ⟨c,fun a => ?_⟩
  have he : c.eval (encode a) = Part.some (encode (d a)) := by
    rw [hc]
    simp only [Encodable.encodek]
    simp
  constructor
  · have hm : encode (d a) ∈ c.eval (encode a) := by simp [he]
    exact Nat.Partrec.Code.evaln_complete.mp hm
  · intro t y hy
    have hm : y ∈ c.eval (encode a) := Nat.Partrec.Code.evaln_sound (k:=t) hy
    simpa [he] using hm

theorem solution_has_single_code (h : LevineProblem) :
    ∃ c : Nat.Partrec.Code, ∀ a : Input,
      ∃ r : Bool, (∃ t, Nat.Partrec.Code.evaln t c (encode a) = some (encode r)) ∧
        (∀ t y, Nat.Partrec.Code.evaln t c (encode a) = some y → y = encode r) ∧
        (r = true ↔ WordExplosive (background a)) := by
  obtain ⟨d,hd,hc⟩ := h
  obtain ⟨c,he⟩ := executable_code hd
  exact ⟨c, fun a => ⟨d a,(he a).1,(he a).2,hc a⟩⟩

end Arena
