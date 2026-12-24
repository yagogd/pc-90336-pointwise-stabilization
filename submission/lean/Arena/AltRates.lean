import Arena.AltProfiles
import Arena.AltSnap

/-! A selected shadow point determines the interval of possible cylinder
rates. A long finite test and the denominator bound make this exact. -/
namespace Arena.Alt
namespace Snap

theorem rate_bound {N k c B lo w h : Int} (hN : 0 < N) (hk : 0 < k)
    (test : N*h-c*w < N) (low : lo*w-B ≤ k*h) :
    (N*lo-k*c)*w ≤ N*(B+k) := by
  have t := Int.mul_lt_mul_of_pos_left test hk
  have d := Int.mul_le_mul_of_nonneg_left low (Int.le_of_lt hN)
  have e : N*(lo*w-B) - N*(k*h) + k*(N*h-c*w) - k*N =
      (N*lo-k*c)*w - N*(B+k) := by grind
  omega

end Snap
namespace Face
open Arena.Slope

variable {f : Face} {b : Field} {D W w : Nat}

def RateTest (c : f.Rates b D) (B : Nat) : Prop :=
  f.m = 0 → ∀ G, Physical b G → Cyl f.T G → SlopeBound G D →
    ∀ x j, 0 ≤ j →
      c.left*j - B ≤ c.den*(G (shift x (times j f.S')) - G x) ∧
      c.den*(G (shift x (times j f.S')) - G x) ≤ c.right*j + B

theorem rate_test (c : f.Rates b D) : ∃ B, RateTest c B := by
  by_cases hm : f.m = 0
  · obtain ⟨B,h⟩ := c.bound hm
    exact ⟨B,fun _ => h⟩
  exact ⟨0,fun h => False.elim (hm h)⟩

namespace Columns
variable (A : f.Columns b D W w)

theorem rates_of_shadow {c : f.Rates b D} {B : Nat} {R d N s a y r : Int}
    (bound : RateTest c B) (hN : 0 < N) (hd : 0 < d)
    (hr : 2*c.den ≤ R) (near : Near N R d s a)
    (hw : 0 < r) (big : 2*d*(B+c.den) < r)
    (hm : f.m = 0) (x : Site) (eq : A.V true x y = A.lower x y)
    (maxi : ∀ t : Int, -r ≤ t → t ≤ r →
      N*(A.V true x (y+t)-A.V true x y) - s*t < N) :
    d*c.left ≤ c.den*a ∧ c.den*a ≤ d*c.right := by
  have test := bound hm A.G A.gphys A.trace.period (A.trace.slope A.slope)
  have hi (t : Int) (hl : -r ≤ t) (hu : t ≤ r) :
      N*(A.lower x (y+t)-A.lower x y) - s*t < N := by
    have e := maxi t hl hu
    rw [eq] at e
    have := Int.mul_le_mul_of_nonneg_left
      (show A.lower x (y+t)-A.lower x y ≤ A.V true x (y+t)-A.lower x y by
        have := A.lower_shadow hm x (y+t); omega) (Int.le_of_lt hN)
    omega
  have pos := (test (f.pt x 0 y) r (Int.le_of_lt hw)).1
  have neg := (test (f.pt x 0 (y+(-r))) r (Int.le_of_lt hw)).2
  rw [← point_step] at pos neg
  rw [show y+(-r)+r = y by omega] at neg
  have neg' : (-c.right)*r - B ≤ c.den*(A.lower x (y+(-r))-A.lower x y) := by
    rw [Int.neg_mul,show A.lower x (y+(-r))-A.lower x y =
      -(A.lower x y-A.lower x (y+(-r))) by omega, Int.mul_neg]
    unfold lower; omega
  have down := hi (-r) (by omega) (by omega)
  rw [Int.mul_neg,← Int.neg_mul] at down
  have low := Snap.rate_bound hN c.den_pos (hi r (by omega) (by omega)) pos
  have high := Snap.rate_bound hN c.den_pos down neg'
  have := Snap.endpoint hN hd c.den_pos hr (Snap.flip near) hw big high
  rw [Int.mul_neg,Int.mul_neg] at this
  exact ⟨Snap.endpoint hN hd c.den_pos hr near hw big low,by omega⟩

end Columns
end Face
end Arena.Alt
