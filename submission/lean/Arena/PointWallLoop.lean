import Arena.PointWallEntry
import Arena.AltTraceGenerate

/-!
For a periodic strip, every unbounded component is fixed by the
primitive translation prescribed for the strip. Two distinct translates
would reach the same last row in violation of the planar crossing lemma.
-/
namespace Arena.Pinned

open Arena.Slope Arena.Point Arena.Alt.Trace

variable {P Q : Site → Prop} {d X Y x y z u : Site} {B : Nat}

private theorem back_shift (x d : Site) : shift (shift x d) (neg d) = x := by
  apply Prod.ext <;> simp only [shift,neg] <;> omega

theorem reach_shift (inv : Invariant P d) (r : Reach P x y) :
    Reach P (shift x d) (shift y d) :=
  translate r d (fun w h => (inv w).mpr h)

theorem reach_unshift (inv : Invariant P d) (r : Reach P (shift x d) (shift y d)) :
    Reach P x y := by
  have inv' (w) (h : P w) : P (shift w (neg d)) := by
    rw [← inv,show shift (shift w (neg d)) d = w by
      apply Prod.ext <;> simp only [shift,neg] <;> omega]
    exact h
  simpa only [back_shift] using translate r (neg d) inv'

theorem component_run (a : Run P X Y x u) (r : Reach P x y) :
    Run (Reach P x) X Y y u := by
  have inv : Invariant (Reach P x) u := by
    intro w
    exact ⟨fun h => reach_unshift a.inv (a.path.symm.trans h),
      fun h => a.path.trans (reach_shift a.inv h)⟩
  have lift (z) (path : Reach P y z) : Reach (Reach P x) y z := by
    induction path with
    | base _ => exact .base r
    | step e q h ih => exact ih.step q ((r.trans e).step q h)
  exact ⟨a.forward,a.row,inv,lift _ (r.symm.trans (a.path.trans (reach_shift a.inv r)))⟩

theorem shift_run (a : Run P X Y x u) (inv : Invariant P d) :
    Run P X Y (shift x d) u := by
  have h := reach_shift inv a.path
  rw [shift_assoc x u d,shift_comm u d,←shift_assoc] at h
  exact ⟨a.forward,a.row,a.inv,h⟩

theorem strip_period (per : Invariant P d) (nx : d ≠ O) (orth : projection X d = 0)
    (det : determinant X d ≠ 0) (bd : ∀ z, P z → (projection X z).natAbs ≤ B)
    (big : Escapes P x) : Reach P x (shift x d) := by
  obtain ⟨u,a⟩ := escaping_run (k:=1) (by simpa only [Int.natCast_one,times_one] using per)
    (by decide) nx orth det bd big
  obtain ⟨w,hw,top⟩ := intMax (Reach P x) (projection X) x (.base a.path.start) B (by
    intro z hz
    have := bd z hz.finish
    omega)
  have pick (z) (hz : Reach P (shift x d) z) : projection X z ≤ projection X w := by
    have r : Reach P x (shift z (neg d)) := by
      apply reach_unshift per
      rw [show shift (shift z (neg d)) d = z by
        apply Prod.ext <;> simp only [shift,neg] <;> omega]
      exact hz
    have h := top _ r
    rw [projection_shift,show projection X (neg d) = 0 by
      simp only [projection,neg,Int.mul_neg] at orth ⊢
      omega] at h
    omega
  obtain ⟨z,f,g⟩ := top_cross (M:=projection X w) (component_run a hw)
    (component_run (shift_run a per) (reach_shift per hw)) det rfl
    (by rw [projection_shift,orth,Int.add_zero]) top pick
  exact f.trans g.symm

#print axioms strip_period

end Arena.Pinned
