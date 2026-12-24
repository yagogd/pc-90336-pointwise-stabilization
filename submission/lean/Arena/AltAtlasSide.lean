import Arena.AltAtlasSectors
import Arena.TiltGap

/-! On both long sides of an enlarged strip, the chamber formula gives
invariance under every forward step along its integer tangent. -/
namespace Arena.Alt
open Arena.Point Arena.Slope

variable {ns : List Site} {B W T : Nat} {n m X x : Site} {u : Field}

theorem parallel_cost (ne : m ≠ O) (par : determinant n m = 0) (x : Site) :
    (projection n x).natAbs ≤ radius n * (projection m x).natAbs := by
  have side (a d : Int) (nz : a ≠ 0) (small : d.natAbs ≤ radius n)
      (eq : a * projection n x = d * projection m x) :
      (projection n x).natAbs ≤ radius n * (projection m x).natAbs := by
    have le := Nat.mul_le_mul_right (projection n x).natAbs (show 1 ≤ a.natAbs by omega)
    rw [Nat.one_mul,← Int.natAbs_mul,eq,Int.natAbs_mul] at le
    exact Nat.le_trans le (Nat.mul_le_mul_right _ small)
  by_cases a : m.1 = 0
  · have nz : m.2 ≠ 0 := fun h => ne (Prod.ext a h)
    apply side _ n.2 nz (by unfold radius; omega)
    simp only [projection,determinant] at *
    grind
  · apply side _ n.1 a (by unfold radius; omega)
    simp only [projection,determinant] at *
    grind

def Collar (n : Site) (W : Nat) (x : Site) : Prop :=
  W ≤ (projection n x).natAbs + radius n ∧ (projection n x).natAbs ≤ W + radius n

theorem side_step (sectors : Sectors ns B u) (thin : ThinList ns) (n X : Site) :
    ∃ W T : Nat, B ≤ W ∧ ∀ x, T ≤ projection X x → Collar n W x → u x = u (shift x X) := by
  let J := B + atlasSize ns * radius X
  let W := radius n + radius n * J + B + 1
  let K := W + radius n + J
  let T := radius X * ((radius n + atlasSize ns) * K) + 1
  refine ⟨W,T,by unfold W; omega,?_⟩
  intro x high hx
  apply sectors
  intro m mem
  have h := atlasSize_le mem
  have step : (projection m X).natAbs ≤ atlasSize ns * radius X :=
    Nat.le_trans (dot_radius m X) (Nat.mul_le_mul_right _ h)
  have lower : J ≤ (projection m x).natAbs := by
    apply Nat.le_of_not_gt
    intro low
    by_cases par : determinant n m = 0
    · have cmp := Nat.le_trans (parallel_cost (thin _ mem) par x)
        (Nat.mul_le_mul_left _ (Nat.le_of_lt low))
      unfold Collar W at hx
      omega
    · have near : NearBox n m K x := by unfold NearBox K; unfold Collar at hx; omega
      have small := Nat.le_trans (NearBox.radius_bound par near)
        (Nat.mul_le_mul_right _ (Nat.add_le_add_left h (radius n)))
      have cost : (projection X x).natAbs ≤ radius X * ((radius n + atlasSize ns)*K) :=
        Nat.le_trans (dot_radius X x) (Nat.mul_le_mul_left _ small)
      unfold T at high
      omega
  unfold Aligned
  rw [projection_shift]
  unfold J at lower
  omega

theorem side_steps (sectors : Sectors ns B u) (thin : ThinList ns) (n X : Site)
    (nx : X ≠ O) (orth : projection n X = 0) :
    ∃ W T : Nat, B ≤ W ∧ ∀ x, T ≤ projection X x → Collar n W x →
      ∀ j : Nat, u x = u (shift x (times j X)) := by
  obtain ⟨W,T,h,one⟩ := side_step sectors thin n X
  refine ⟨W,T,h,?_⟩
  intro x high near j
  induction j with
  | zero => simp [shift_O]
  | succ j ih =>
    rw [Int.natCast_succ,times_add,times_one,← shift_assoc]
    apply ih.trans
    apply one
    · change _ ≤ dot X _
      rw [dot_shift,dot_times]
      have nonneg := Int.mul_nonneg (Int.natCast_nonneg j) (Int.le_of_lt (self_pos nx))
      change _ ≤ dot X x at high
      change 0 ≤ _ * dot X X at nonneg
      omega
    · have eq : projection n (shift x (times j X)) = projection n x := by
        change dot n _ = dot n _
        change dot n X = 0 at orth
        rw [dot_shift,dot_times,orth,Int.mul_zero,Int.add_zero]
      unfold Collar
      rw [eq]
      exact near

end Arena.Alt
