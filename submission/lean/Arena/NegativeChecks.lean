import Arena.Single
import Arena.Adversarial
namespace Arena.NegativeChecks
theorem single_false_at_center (a : Input) (k m t : Nat) :
    Single.run (a,k,k,k,m,t) = false := by
  have maj : Majorant (background a) (pin O m) (fun _ => m) := by
    refine ⟨?_, pin_le O m⟩
    intro x
    have := background_stable a x
    simp only [incoming]
    omega
  have up : relax (background a) (pin O m) t O ≤ m := relax_le maj _ _
  have orig : ConeMachine.site k k k = O := by simp [O,ConeMachine.site]
  cases h : Single.run (a,k,k,k,m,t) with
  | false => rfl
  | true =>
    have := (Single.test_spec a k k k m t).mp h
    rw [orig, show radius O = 0 by decide] at this
    omega

theorem single_shortcut (a : Input) (k i j m t : Nat)
    (small : m < 2*radius (ConeMachine.site k i j)) : Single.run (a,k,i,j,m,t) = true := by
  apply (Single.test_spec a k i j m t).mpr
  omega

/- Any fixed finite bound on the universal quantifier becomes vacuous if
   one is free to move the trial site after choosing it. -/
theorem finite_height_cheat (a : Input) (M : Nat) :
    ∃ k i j, ∀ m ≤ M, Single.run (a,k,i,j,m,0) = true := by
  refine ⟨0,M+1,0,?_⟩
  intro m hm
  apply single_shortcut
  simp only [radius,ConeMachine.site]
  omega

theorem finite_height_counterexample :
    ¬ WordExplosive (background Adversarial.checker) ∧
    ∀ M : Nat, ∃ k i j, ∀ m ≤ M, Single.run (Adversarial.checker,k,i,j,m,0) = true :=
  ⟨mt (wordExplosive_iff _).mp Adversarial.checker_no,finite_height_cheat _⟩

end Arena.NegativeChecks
