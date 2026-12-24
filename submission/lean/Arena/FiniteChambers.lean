import Arena.FiniteShapeCode
import Arena.AltAtlasLeast

/-! The chamber hypothesis controls only the regions away from all
separating lines. At this stage no periodicity on a strip is assumed.
The auxiliary period of a chamber need not be primitive. -/

namespace Arena.Finite

open Slope Alt

def Chambers (ns : List Site) (B P : Nat) (u : Signed) : Prop :=
  ∀ x y, Congruent P x y → (∀ n ∈ ns, Alt.Aligned B n x y) → u x = u y

variable {V ns : List Site} {p q k B P : Nat} {n X x y v : Site} {f h u : Signed}

theorem lift_chamber (hp : 0 < p) (hq : 0 < q) (aff : Affine p q v f)
    (cong : Congruent (p*q) x y)
    (mx : support V x = projection (liftSlope p q v) x)
    (my : support V y = projection (liftSlope p q v) y)
    (agree : h y - h x = f y - f x) :
    h x - plane V (p*q) x = h y - plane V (p*q) y := by
  obtain ⟨w,rfl⟩ := cong
  let i : Site := (w.1*q,w.2*p)
  let a := times (p*q : Nat) w
  have move : shift x a = moveBy p q i x := by
    apply Prod.ext <;> simp only [moveBy,shift,a,times,Int.natCast_mul,i] <;> grind
  have eq : projection (liftSlope p q v) a = dot v i * (p*q : Nat) := by
    simp only [projection,dot,liftSlope,a,times,Int.natCast_mul,i]
    grind
  have pos := Nat.mul_pos hp hq
  change h (shift x a) - h x = f (shift x a) - f x at agree
  rw [move,aff,← move] at agree
  dsimp only [a] at agree
  unfold plane
  rw [mx,my,projection_shift,eq,Int.add_mul_ediv_right _ _ (by omega)]
  omega

theorem Chambers.sides (ch : Chambers ns B P u) (thin : ThinList ns) (n X : Site)
    (nx : X ≠ O) (orth : projection n X = 0) :
    ∃ W T : Nat, B ≤ W ∧ ∀ x, T ≤ projection X x → Collar n W x →
      ∀ k : Nat, P ∣ k → u x = u (shift x (times k X)) := by
  let z := times P X
  let J := B + atlasSize ns * radius z
  let W := radius n + radius n * J + B + 1
  let K := W + radius n + J
  let T := radius X * ((radius n + atlasSize ns) * K) + 1
  have one (x : Site) (high : T ≤ projection X x) (hx : Collar n W x) :
      u x = u (shift x z) := by
    apply ch _ _ ⟨X,rfl⟩
    intro m mem
    have h := atlasSize_le mem
    have step : (projection m z).natAbs ≤ atlasSize ns * radius z :=
      Nat.le_trans (projection_size m z) (Nat.mul_le_mul_right _ h)
    have lower : J ≤ (projection m x).natAbs := by
      apply Nat.le_of_not_gt
      intro low
      by_cases par : determinant n m = 0
      · have cmp := Nat.le_trans (parallel_cost (thin _ mem) par x)
          (Nat.mul_le_mul_left _ (Nat.le_of_lt low))
        unfold Collar W at hx
        omega
      · have near : Point.NearBox n m K x := by unfold Point.NearBox K; unfold Collar at hx; omega
        have small := Nat.le_trans (Point.NearBox.radius_bound par near)
          (Nat.mul_le_mul_right _ (Nat.add_le_add_left h (radius n)))
        have cost : (projection X x).natAbs ≤ radius X * ((radius n + atlasSize ns)*K) :=
          Nat.le_trans (projection_size X x) (Nat.mul_le_mul_left _ small)
        unfold T at high
        omega
    unfold Alt.Aligned
    rw [projection_shift]
    unfold J at lower
    dsimp only [z] at step lower
    omega
  refine ⟨W,T,by unfold W; omega,?_⟩
  rintro x high near _ ⟨j,rfl⟩
  induction j with
  | zero => simp [shift_O]
  | succ j ih =>
    rw [Nat.mul_succ,Int.natCast_add,times_add,← shift_assoc]
    apply ih.trans
    apply one
    · change _ ≤ dot X _
      rw [dot_shift,dot_times]
      have nonneg := Int.mul_nonneg (Int.natCast_nonneg (P*j)) (Int.le_of_lt (Point.self_pos nx))
      change _ ≤ dot X x at high
      change 0 ≤ _ * dot X X at nonneg
      omega
    · have eq : projection n (shift x (times (P*j : Nat) X)) = projection n x := by
        change dot n _ = dot n _
        change dot n X = 0 at orth
        rw [dot_shift,dot_times,orth,Int.mul_zero,Int.add_zero]
      unfold Collar
      rw [eq]
      exact near

end Arena.Finite
