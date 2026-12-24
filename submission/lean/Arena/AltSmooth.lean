import Arena.AltBasis
import Arena.AltPlateau

/-! A finite affine support window with an interior rational derivative.
The centre lies a bounded distance from the original ray, independent
of the height and maximizers of the physical field. -/
namespace Arena.Alt
open Arena.Slope

private theorem bend_lower (J : Int) (hJ : 0 ≤ J) (y : Int) :
    2*J*(y.natAbs:Int) - J*J ≤ bend J y := by
  by_cases lo : y ≤ -J
  · have c : clip J y = -J := by unfold clip; omega
    rw [bend,c,show (y.natAbs:Int) = -y by omega]
    grind
  by_cases hi : J ≤ y
  · have c : clip J y = J := by unfold clip; omega
    rw [bend,c,show (y.natAbs:Int) = y by omega]
    omega
  have c : clip J y = y := by unfold clip; omega
  have sq : 0 ≤ (J-(y.natAbs:Int))*(J-(y.natAbs:Int)) := by
    by_cases h : 0 ≤ J-(y.natAbs:Int)
    · exact Int.mul_nonneg h h
    simpa only [Int.neg_mul_neg] using Int.mul_nonneg (by omega : 0 ≤ -(J-(y.natAbs:Int)))
      (by omega : 0 ≤ -(J-(y.natAbs:Int)))
  have eq : bend J y = (2*J*(y.natAbs:Int) - J*J) + (J-(y.natAbs:Int))*(J-(y.natAbs:Int)) := by
    rw [bend,c]
    by_cases hy : y < 0
    · rw [show (y.natAbs:Int) = -y by omega]; grind
    rw [show (y.natAbs:Int) = y by omega]; grind
  omega

private def bowl (a b κ J y : Int) :=
  (2*κ*J)*(a+b)*y + (κ*(b-a)-1)*bend J y

private theorem bowl_lower {a b κ J : Int} (hab : a < b) (hκ : 0 < κ) (hJ : 0 < J)
    (y : Int) :
    4*J*(κ*max (a*y) (b*y) - y.natAbs) + 2*J*(y.natAbs:Int) ≤
      bowl a b κ J y + (κ*(b-a)-1)*(J*J) := by
  have hpos : 0 ≤ κ*(b-a)-1 := by
    have := Int.mul_pos hκ (by omega : 0 < b-a)
    omega
  have lower := Int.mul_le_mul_of_nonneg_left (bend_lower J (by omega) y) hpos
  have eq : 4*J*(κ*max (a*y) (b*y) - y.natAbs) + 2*J*(y.natAbs:Int) =
      (2*κ*J)*(a+b)*y + (κ*(b-a)-1)*(2*J*(y.natAbs:Int)) := by
    by_cases hy : 0 ≤ y
    · have h := Int.mul_le_mul_of_nonneg_right (Int.le_of_lt hab) hy
      rw [Int.max_eq_right h,show (y.natAbs:Int) = y by omega]
      grind
    have h := Int.mul_le_mul_of_nonpos_right (Int.le_of_lt hab) (by omega : y ≤ 0)
    rw [Int.max_eq_left h,show (y.natAbs:Int) = -y by omega]
    grind
  rw [Int.mul_sub (κ*(b-a)-1)] at lower
  unfold bowl
  omega

private theorem bowl_slope {a b κ J : Int} (hab : a < b) (hκ : 0 < κ) (hJ : 0 < J)
    (y : Int) : ∃ c : Int,
      4*κ*J*a + 2*J ≤ c ∧ c + 2*J ≤ 4*κ*J*b ∧
      ∀ t, bowl a b κ J (y+t) - bowl a b κ J y ≤ c*t + (κ*(b-a)-1)*(t*t) := by
  let L := κ*(b-a)-1
  have hpos : 0 ≤ L := by
    have := Int.mul_pos hκ (by omega : 0 < b-a)
    unfold L; omega
  let c := (2*κ*J)*(a+b) + L*(2*clip J y)
  have hc := clip_bound (Int.le_of_lt hJ) y
  refine ⟨c,?_,?_,?_⟩
  · have hl := Int.mul_le_mul_of_nonneg_left (by omega : -(2*J) ≤ 2*clip J y) hpos
    have e : c = 4*κ*J*a + 2*J + (L*(2*clip J y) - L*(-(2*J))) := by
      unfold c L; grind
    omega
  · have hu := Int.mul_le_mul_of_nonneg_left (by omega : 2*clip J y ≤ 2*J) hpos
    have e : c = 4*κ*J*b - 2*J - (L*(2*J)-L*(2*clip J y)) := by
      unfold c L; grind
    omega
  intro t
  have h := Int.mul_le_mul_of_nonneg_left (bend_error (Int.le_of_lt hJ) y t) hpos
  have eq : bowl a b κ J (y+t)-bowl a b κ J y-c*t =
      L * (bend J (y+t) - bend J y - 2*clip J y*t) := by
    unfold bowl c L; grind
  have h' : L * (bend J (y+t) - bend J y - 2*clip J y*t) ≤ L*(t*t) := by
    apply Int.mul_le_mul_of_nonneg_left _ hpos
    have := bend_error (Int.le_of_lt hJ) y t
    omega
  unfold L at h' eq
  omega

private theorem max_on_interval (v : Int → Int) (W : Nat) :
    ∃ z, z.natAbs ≤ W ∧ ∀ x : Int, x.natAbs ≤ W → v x ≤ v z := by
  obtain ⟨K,b⟩ := finite_signed_bound (fun y => v y.1) W
  exact intMax (fun i : Int => i.natAbs ≤ W) v 0 (by simp) K (fun i hi => by
    have e : (v i).natAbs ≤ K := b (i,0) (by simp [Box,hi])
    omega)

namespace Face
variable (f : Face)

def Support (U : Int → Int) (H R κ : Nat) (N c o : Int) : Prop :=
  0 < N ∧ N ≤ 2*(κ:Int)*(c-N*f.lo) ∧ N ≤ 2*(κ:Int)*(N*f.hi-c) ∧
    ∀ t : Int, t.natAbs ≤ H → (R:Int)*(N*(U (o+t)-U o) - c*t) ≤ N

/-- All input windows and all bounds are fixed before the choice of U.
Only the centre and the derivative can depend on that word. -/
theorem finite_support (H R C : Nat) {κ : Nat} (hκ : 0 < κ) :
    ∃ (W : Nat) (N : Int), ∀ (U : Int → Int) (M : Int),
      M ≤ U 0 →
      (∀ y : Int, y.natAbs ≤ W → (κ:Int)*(U y-M) ≤
        (κ:Int)*(max (f.lo*y) (f.hi*y)+C) - ↑y.natAbs) →
      ∃ c o : Int, o.natAbs + H ≤ W ∧ M ≤ U o + ↑W ∧ f.Support U H R κ N c o := by
  let L := (κ:Int)*(f.hi-f.lo)-1
  have hκ' : (0:Int) < κ := by omega
  have hL : 0 ≤ L := by
    have := Int.mul_pos hκ' (show 0 < f.hi-f.lo by have := f.proper; omega)
    unfold L; omega
  let J := (R:Int)*(L*((H:Int)*H))+1
  have hJ : 0 < J := by
    have := Int.mul_nonneg (Int.natCast_nonneg R) (Int.mul_nonneg hL
      (Int.mul_nonneg (Int.natCast_nonneg H) (Int.natCast_nonneg H)))
    unfold J; omega
  let N := 4*(κ:Int)*J
  have hN : 0 < N := Int.mul_pos (Int.mul_pos (by decide) hκ') hJ
  let K := N*C + L*(J*J)
  let A := K.natAbs
  obtain ⟨A',hb⟩ := finite_signed_bound (fun y => bowl f.lo f.hi κ J y.1) A
  let W := A + H + A'
  refine ⟨W,N,?_⟩
  intro U M hu upper
  let score (y : Int) := N*(U y-M) - bowl f.lo f.hi κ J y
  obtain ⟨o,how,best⟩ := max_on_interval score W
  have plus : 0 ≤ score o := by
    have := best 0 (by simp)
    have a := Int.mul_nonneg (Int.le_of_lt hN) (show 0 ≤ U 0-M by omega)
    have zero : bowl f.lo f.hi κ J 0 = 0 := by
      have hc : clip J 0 = 0 := by unfold clip; omega
      simp [bowl,bend,hc]
    unfold score at *
    rw [zero] at this
    omega
  have ho : o.natAbs ≤ A := by
    have e := bowl_lower f.proper hκ' hJ o
    have h := Int.mul_le_mul_of_nonneg_left (upper o how) (show 0 ≤ 4*J by omega)
    have rearr : 4*J*((κ:Int)*(U o-M))=N*(U o-M) := by unfold N; grind
    have rhs : 4*J*((κ:Int)*(max (f.lo*o) (f.hi*o)+C) - ↑o.natAbs) =
        4*J*((κ:Int)*max (f.lo*o) (f.hi*o)-↑o.natAbs)+N*C := by unfold N; grind
    rw [rearr,rhs] at h
    have hx := Int.mul_le_mul_of_nonneg_right (show 1 ≤ 2*J by omega) (Int.natCast_nonneg o.natAbs)
    rw [Int.one_mul] at hx
    unfold score at plus
    unfold A K L
    omega
  have near : o.natAbs + H ≤ W := by unfold W; omega
  obtain ⟨c,low,high,err⟩ := bowl_slope f.proper hκ' hJ o
  refine ⟨c,o,near,?_,hN,?_,?_,?_⟩
  · have b : (bowl f.lo f.hi κ J o).natAbs ≤ A' := hb (o,0) (by simp [Box,ho])
    unfold score at plus
    by_cases sign : 0 ≤ U o-M
    · omega
    have := Int.mul_le_mul_of_nonpos_right (show 1 ≤ N from hN) (by omega : U o-M ≤ 0)
    rw [Int.one_mul] at this
    unfold W; omega
  · have h := Int.mul_le_mul_of_nonneg_left (by unfold N; omega : 2*J ≤ c-N*f.lo) (show 0 ≤ 2*(κ:Int) by omega)
    rw [show 2*(κ:Int)*(2*J) = N by unfold N; grind] at h
    exact h
  · have h := Int.mul_le_mul_of_nonneg_left (by unfold N; omega : 2*J ≤ N*f.hi-c) (show 0 ≤ 2*(κ:Int) by omega)
    rw [show 2*(κ:Int)*(2*J) = N by unfold N; grind] at h
    exact h
  intro t ht
  have compare := best (o+t) (by omega)
  unfold score at compare
  rw [Int.mul_sub N (U (o+t)),Int.mul_sub N (U o)] at compare
  have h1 := err t
  have sq : t*t ≤ (H:Int)*H := by
    have := Int.mul_nonneg (show 0 ≤ (H:Int)-t by omega) (show 0 ≤ (H:Int)+t by omega)
    rw [show ((H:Int)-t)*(↑H+t) = (H:Int)*H-t*t by grind] at this
    omega
  have bound := Int.mul_le_mul_of_nonneg_left sq hL
  have a : N*(U (o+t)-U o) - c*t ≤ L*((H:Int)*H) := by
    rw [Int.mul_sub]
    unfold L at bound ⊢
    omega
  have b := Int.mul_le_mul_of_nonneg_left a (Int.natCast_nonneg R)
  have aux : J ≤ N := by
    have := Int.mul_le_mul_of_nonneg_right (show 1 ≤ 4*(κ:Int) by omega) (Int.le_of_lt hJ)
    rw [Int.one_mul] at this
    exact this
  unfold J at aux
  omega

end Face
end Arena.Alt
