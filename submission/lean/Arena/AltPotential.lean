import Arena.AltBlocks

/-! A purely integral potential for a confined path. A block chooses the
linear part at its initial ordinate. The clipping threshold controls
outward excursions and the squared error is uniform over whole blocks. -/
namespace Arena.Alt

def clip (H y : Int) := max (-H) (min H y)
def bend (H y : Int) := 2*clip H y*y - clip H y*clip H y
def value (K H : Int) (z : Site) := K*z.1 - bend H z.2
def tilt (H : Int) (z : Site) := -(2*clip H z.2)

variable {H K D M J : Int} {z w : Site}

theorem clip_bound (hH : 0 ≤ H) (y : Int) : -H ≤ clip H y ∧ clip H y ≤ H := by
  unfold clip
  omega

private theorem posOfNeg {a b : Int} (ha : a ≤ 0) (hb : b ≤ 0) : 0 ≤ a*b := by
  simpa only [Int.neg_mul_neg] using Int.mul_nonneg (by omega : 0 ≤ -a) (by omega : 0 ≤ -b)

private theorem square (a : Int) : 0 ≤ a*a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  exact posOfNeg (by omega) (by omega)

theorem bend_nonneg (hH : 0 ≤ H) (y : Int) : 0 ≤ bend H y := by
  have prod : 0 ≤ clip H y * (2*y-clip H y) := by
    by_cases nonneg : 0 ≤ y
    · exact Int.mul_nonneg (by unfold clip; omega) (by unfold clip; omega)
    exact posOfNeg (by unfold clip; omega) (by unfold clip; omega)
  rw [show bend H y = clip H y * (2*y-clip H y) by unfold bend; grind]
  exact prod

theorem value_zero (hH : 0 ≤ H) (K : Int) : value K H O = 0 := by
  have hc : clip H 0 = 0 := by unfold clip; omega
  simp [value,bend,O,hc]

theorem bend_error (hH : 0 ≤ H) (y t : Int) :
    bend H (y+t) - bend H y ≤ 2*clip H y*t + t*t := by
  have sign : (clip H (y+t) - clip H y) * (y - clip H y) ≤ 0 := by
    by_cases lo : y ≤ -H
    · exact Int.mul_nonpos_of_nonneg_of_nonpos (by unfold clip; omega) (by unfold clip; omega)
    by_cases hi : H ≤ y
    · exact Int.mul_nonpos_of_nonpos_of_nonneg (by unfold clip; omega) (by unfold clip; omega)
    rw [show clip H y = y by unfold clip; omega, Int.sub_self, Int.mul_zero]
    omega
  have sq := square (t-(clip H (y+t)-clip H y))
  have eq : bend H (y+t)-bend H y = 2*clip H y*t + t*t +
      2*((clip H (y+t)-clip H y)*(y-clip H y)) -
      (t-(clip H (y+t)-clip H y))*(t-(clip H (y+t)-clip H y)) := by
    unfold bend
    grind
  omega

theorem tilt_bounds (hH : 0 ≤ H) (hs : 2*H = K*M) (z : Site) :
    -(K*M) ≤ tilt H z ∧ tilt H z ≤ K*M := by
  have := clip_bound hH z.2
  unfold tilt
  omega

theorem value_le (hH : 0 ≤ H) (K : Int) (z : Site) : value K H z ≤ K*z.1 := by
  have := bend_nonneg hH z.2
  unfold value
  omega

theorem value_progress (hH : 0 ≤ H) (hD : 0 < D)
    (large : D*(J*J) < K) (bound : -J ≤ w.2 ∧ w.2 ≤ J)
    (gain : K ≤ D*projection (K,tilt H z) w) :
    value K H z + 1 ≤ value K H (shift z w) := by
  have sq : w.2*w.2 ≤ J*J := by
    have := Int.mul_nonneg (by omega : 0 ≤ J-w.2) (by omega : 0 ≤ J+w.2)
    rw [show (J-w.2)*(J+w.2) = J*J-w.2*w.2 by grind] at this
    omega
  have pos : J*J < projection (K,tilt H z) w :=
    Int.lt_of_mul_lt_mul_left (Int.lt_of_lt_of_le large gain) (Int.le_of_lt hD)
  have := bend_error hH z.2 w.2
  simp only [projection,tilt,Int.neg_mul] at pos
  simp only [value,shift,Int.mul_add]
  omega

end Arena.Alt
