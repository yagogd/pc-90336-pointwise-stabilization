import Arena.Levine
import Arena.FiniteAtlasDecision
import Arena.FiniteStripNoEffective
import Arena.PinZero

/-! Reduction to the single outstanding class of rejection certificates.
The verifier need not classify the dimension and need not recover a bound
on gradients. Soundness is required on the whole residual domain. -/

namespace Arena.Finite
open Slope Torus

set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000

def FullDim (z : Probe) : Prop :=
  HasArea (background z.1.1) (width z.1.1) (height z.1.1)

theorem Eligible.strip_complete {z : Probe} (hz : Eligible z) (thin : ¬ FullDim z)
    (no : ¬ Possible z) : ∃ w, stripNoTest z w = true := by
  obtain ⟨D,d,u⟩ := setting_of_explosive (Nat.succ_pos _) (Nat.succ_pos _)
    (background_axial z.1.1) (background_stable z.1.1) hz.2
  refine stripNoTest_complete u thin ?_ no
  apply Classical.byContradiction
  intro single
  have point := (pointTest_spec _).mpr (u.point
    (fun v lv => Classical.byContradiction (fun e => single ⟨v,lv,e⟩)))
  have eq := (screen_point_iff _).mpr point
  rw [hz.1] at eq
  cases eq

theorem pc_of_polygon {β : Type} [Primcodable β] [Inhabited β]
    {test : Probe → β → Bool} (run : Computable₂ test)
    (safe : ∀ z, Eligible z → ∀ w, test z w = true → ¬ Possible z)
    (done : ∀ z, Eligible z → FullDim z → ¬ Possible z → ∃ w, test z w = true) :
    PCProblem raw := by
  let both := fun z (w : StripNoCode × β) => stripNoTest z w.1 || test z w.2
  have eft : Computable₂ both :=
    Primrec.or.to_comp.comp
      (stripNoTest_pr.to_comp.comp Computable.fst (Computable.fst.comp Computable.snd))
      (run.comp Computable.fst (Computable.snd.comp Computable.snd))
  apply pc_of_rejections levine eft
  intro z hz
  constructor
  · intro no
    by_cases dim : FullDim z
    · obtain ⟨w,hw⟩ := done z hz dim no
      exact ⟨(default,w),Bool.or_eq_true _ _ |>.mpr (.inr hw)⟩
    · obtain ⟨w,hw⟩ := hz.strip_complete dim no
      exact ⟨(w,default),Bool.or_eq_true _ _ |>.mpr (.inl hw)⟩
  · rintro ⟨w,e⟩
    exact (Bool.or_eq_true _ _ |>.mp e).elim stripNoTest_sound (safe z hz w.2)

#print axioms pc_of_polygon
end Arena.Finite
