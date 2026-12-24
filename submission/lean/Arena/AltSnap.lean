import Arena.AltApprox

/-! Rounding a supporting line and its finitely many offsets with one
denominator. All inequalities are integral. Plateau precision must be
multiplied by the upper bound on the denominator. -/
namespace Arena.Alt
namespace Snap

variable {N R d c a : Int}

theorem contract {P B x : Int} (hN : 0 < N) (hB : 0 ≤ B) (le : B ≤ P)
    (h : P*x < N) : B*x < N := by
  by_cases hx : 0 ≤ x
  · exact Int.lt_of_le_of_lt (Int.mul_le_mul_of_nonneg_right le hx) h
  have := Int.mul_nonpos_of_nonneg_of_nonpos hB (show x ≤ 0 by omega)
  omega

theorem flip (h : Near N R d c a) : Near N R d (-c) (-a) := by
  unfold Near at *
  rw [show N*(-a)-d*(-c) = -(N*a-d*c) by grind, Int.mul_neg]
  omega

theorem interior {k lo : Int} (hN : 0 < N) (hd : 0 < d) (hk : 0 ≤ k)
    (hr : k ≤ R) (h : Near N R d c a) (margin : N ≤ k*(c-N*lo)) : d*lo < a := by
  have h1 := contract hN hk hr (flip h).2
  rw [show N*(-a)-d*(-c) = d*c-N*a by grind] at h1
  apply Classical.byContradiction
  intro neg
  have h2 := Int.mul_le_mul_of_nonneg_left (show a ≤ d*lo by omega) (Int.le_of_lt hN)
  have h3 := Int.mul_le_mul_of_nonneg_left (show d*(c-N*lo) ≤ d*c-N*a by
    rw [Int.mul_sub,show d*(N*lo)=N*(d*lo) by grind]; omega) hk
  have h4 := Int.mul_le_mul_of_nonneg_left margin (Int.le_of_lt hd)
  have h5 := Int.mul_le_mul_of_nonneg_right (show 1 ≤ d from hd) (Int.le_of_lt hN)
  rw [Int.one_mul] at h5
  rw [Int.mul_left_comm k d] at h3
  omega

theorem exchange {P w β i j u v e : Int}
    (hN : 0 < N) (hd : 0 < d) (hw : -w ≤ β ∧ β ≤ w) (hR : w+3 ≤ R)
    (hP : R*d ≤ P) (h : Near N R d c a)
    (hi : Near N R d i u) (hj : Near N R d j v)
    (hit : P*(N*e-c*β+i-j) < N) :
    d*e ≤ a*β + v - u := by
  have wn : 0 ≤ w := by omega
  have hR' : 0 < R := by omega
  have h1 := contract hN (Int.le_of_lt (Int.mul_pos hR' hd)) hP hit
  have h2 : -(R*(N*a-d*c))*β ≤ N*w := by
    by_cases hβ : 0 ≤ β
    · have h2 := Int.mul_le_mul_of_nonneg_right (show -(R*(N*a-d*c)) ≤ N by
        have := h.1; omega) hβ
      exact Int.le_trans h2 (Int.mul_le_mul_of_nonneg_left hw.2 (Int.le_of_lt hN))
    · have h2 := Int.mul_le_mul_of_nonneg_right (Int.le_of_lt h.2) (show 0 ≤ -β by omega)
      rw [Int.mul_neg,← Int.neg_mul] at h2
      exact Int.le_trans h2 (Int.mul_le_mul_of_nonneg_left (by omega) (Int.le_of_lt hN))
  have eq : N*R*(d*e-(a*β+v-u)) =
      R*d*(N*e-c*β+i-j) + R*(N*u-d*i) - R*(N*v-d*j) + (-(R*(N*a-d*c)))*β := by
    grind
  apply Classical.byContradiction
  intro neg
  have low := Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ d*e-(a*β+v-u))
    (Int.le_of_lt (Int.mul_pos hN hR'))
  rw [Int.mul_one,eq] at low
  have gap := Int.mul_le_mul_of_nonneg_left hR (Int.le_of_lt hN)
  rw [Int.mul_add] at gap
  have := hi.2
  have := hj.1
  omega

theorem endpoint {k lo B w : Int} (hN : 0 < N) (hd : 0 < d) (hk : 0 < k)
    (hr : 2*k ≤ R) (h : Near N R d c a)
    (hw : 0 < w) (big : 2*d*B < w) (bound : (N*lo-k*c)*w ≤ N*B) :
    d*lo ≤ k*a := by
  have h1 := contract hN (show 0 ≤ 2*k by omega) hr (flip h).2
  rw [show N*(-a)-d*(-c) = d*c-N*a by grind] at h1
  have h2 := Int.mul_le_mul_of_nonneg_right (Int.le_of_lt h1) (Int.le_of_lt hw)
  have h3 := Int.mul_le_mul_of_nonneg_left bound (show 0 ≤ 2*d by omega)
  have h4 := Int.mul_lt_mul_of_pos_left big hN
  rw [show 2*d*(N*B) = N*(2*d*B) by grind] at h3
  have eq : 2*N*w*(d*lo-k*a) =
      2*d*((N*lo-k*c)*w) + 2*k*(d*c-N*a)*w := by grind
  apply Classical.byContradiction
  intro neg
  have low := Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ d*lo-k*a)
    (Int.le_of_lt (Int.mul_pos (show 0 < 2*N by omega) hw))
  rw [Int.mul_one,eq,Int.mul_assoc 2 N w] at low
  omega

end Snap
end Arena.Alt
