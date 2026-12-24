import Arena.FiniteChambers

/-! On a strip tending to infinity along X the rounded support has
constant increments in any multiple of kX, even if several slopes tie
in the limit. -/

namespace Arena.Finite

open Slope Alt

variable {V : List Site} {n X w x : Site} {W k j : Nat}

theorem projection_decomp (X w x : Site) :
    projection X X * projection w x =
      projection w X * projection X x +
      projection w (Point.perp X) * projection (Point.perp X) x := by
  simp only [projection,Point.perp]
  grind

def tailStart (V : List Site) (X : Site) (W : Nat) :=
  atlasSize (planeNormals V) * radius (Point.perp X) * (radius (Point.perp X) * W) + 1

theorem tail_positive (nx : X ≠ O) (ne : n ≠ O) (orth : projection n X = 0)
    (small : (projection n x).natAbs ≤ W) (high : tailStart V X W ≤ projection X x)
    (mem : w ∈ planeNormals V) (pos : 0 < projection w X) :
    0 < projection w x := by
  have par : determinant (Point.perp X) n = 0 := by
    simp only [determinant,Point.perp,projection] at orth ⊢
    grind
  have lat := Nat.le_trans (parallel_cost ne par x) (Nat.mul_le_mul_left _ small)
  have size := Nat.le_trans (projection_size w (Point.perp X))
    (Nat.mul_le_mul_right _ (atlasSize_le mem))
  have err := Nat.mul_le_mul size lat
  rw [← Int.natAbs_mul] at err
  have large := Int.mul_le_mul_of_nonneg_right (show 1 ≤ projection w X by omega)
    (show 0 ≤ projection X x by omega)
  rw [Int.one_mul] at large
  have fact := projection_decomp X w x
  have gt : 0 < projection X X * projection w x := by
    unfold tailStart at high
    omega
  apply Int.lt_of_not_ge
  intro low
  exact Int.not_le_of_gt gt (Int.mul_nonpos_of_nonneg_of_nonpos
    (Int.le_of_lt (Point.self_pos nx)) low)

theorem support_move (nx : X ≠ O) (ne : n ≠ O) (orth : projection n X = 0)
    (small : (projection n x).natAbs ≤ W) (high : tailStart V X W ≤ projection X x) (r : Nat) :
    support V (shift x (times r X)) = support V x + (r:Int) * support V X := by
  obtain ⟨v,hv,mx⟩ := support_hit V x
  obtain ⟨m,hm,best⟩ := support_hit V X
  have mv : support V X = projection v X := by
    have le := support_ge hv X
    have ge := support_ge hm x
    apply Int.le_antisymm _ le
    apply Int.le_of_not_gt
    intro strict
    have pos : 0 < projection (vec v m) X := by rw [pair_projection]; omega
    have rise := tail_positive nx ne orth small high (planeNormals_mem hv hm) pos
    rw [pair_projection] at rise
    omega
  obtain ⟨w,hw,eq⟩ := support_hit V (shift x (times r X))
  have lower := support_ge hv (shift x (times r X))
  have upper := Int.add_le_add (support_ge hw x)
    (Int.mul_le_mul_of_nonneg_left (support_ge hw X) (Int.natCast_nonneg r))
  have formula (u : Site) : projection u (shift x (times r X)) =
      projection u x + (r:Int)*projection u X := by
    rw [projection_shift]; exact congrArg (projection u x + ·) (dot_times ..)
  rw [formula] at lower eq
  rw [← mx,← mv] at lower
  exact Int.le_antisymm (Int.le_trans (Int.le_of_eq eq) upper) lower

theorem plane_move (hk : 0 < k) (nx : X ≠ O) (ne : n ≠ O) (orth : projection n X = 0)
    (small : (projection n x).natAbs ≤ W) (high : tailStart V X W ≤ projection X x)
    (j : Nat) :
    plane V k (shift x (times (k*j : Nat) X)) =
      plane V k x + (j:Int)*support V X := by
  unfold plane
  rw [support_move nx ne orth small high,Int.natCast_mul]
  have e : (k:Int)*j*support V X = ((j:Int)*support V X)*k := by grind
  rw [e,Int.add_mul_ediv_right _ _ (by omega)]

end Arena.Finite
