import Arena.AltRadiusSlide

/-! No multiple lies in the support hull. A near-parallel test with
nonzero determinant would, after sliding, put the two endpoints of a
crossing cell strictly on opposite sides of the base. -/
namespace Arena.Alt.Radius
open Arena.Slope

variable {A : Site → Prop} {Pair : Site → Site → Prop} {L C : Nat}
  {x p q u : Site} {s : Int}

private theorem side (u x p : Site) (s : Int) :
    u.1*(s*determinant x p) = x.1*(s*determinant u p)-p.1*(s*determinant u x) := by
  simp only [determinant]; grind

private theorem left_of_ray (hx : 0 < x.1) (hu : 0 < u.1)
    (up : 0 < s*determinant u p) (e : 0 < s*determinant u x)
    (hb : p.1 ≤ band L C u.1) (tiny : s*determinant u x * band L C u.1 < x.1) :
    0 < s*determinant x p := by
  have a := Int.mul_le_mul_of_nonneg_left (show 1 ≤ s*determinant u p from up) (Int.le_of_lt hx)
  rw [Int.mul_one] at a
  have b := Int.mul_le_mul_of_nonneg_right hb (Int.le_of_lt e)
  rw [Int.mul_comm (band L C u.1)] at b
  have eq := side u x p s
  apply Int.lt_of_not_ge
  intro neg
  have := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hu) neg
  omega

private theorem right_of_ray (hx : 0 < x.1) (hu : 0 < u.1) (hq : 0 < q.1)
    (lo : s*determinant u q ≤ 0) (e : 0 < s*determinant u x) :
    s*determinant x q < 0 := by
  have := Int.mul_pos hq e
  have := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hx) lo
  have := side u x q s
  apply Int.lt_of_not_ge
  intro neg
  have := Int.mul_nonneg (Int.le_of_lt hu) neg
  omega

private theorem opposed (hs : s = 1 ∨ s = -1) (hp : 0 < s*determinant x p)
    (hq : s*determinant x q < 0) : determinant x p * determinant x q < 0 := by
  have := Int.mul_neg_of_pos_of_neg hp hq
  rcases hs with rfl|rfl <;> simpa [Int.neg_mul,Int.mul_neg] using this

theorem band_lower (L C : Nat) {m : Int} (hm : 0 < m) : (L:Int)*m ≤ band L C m := by
  have := Int.mul_nonneg (Int.natCast_nonneg L) (Int.le_of_lt hm)
  have := Int.mul_nonneg (Int.natCast_nonneg C) (Int.le_of_lt hm)
  rw [band,Int.add_mul,Int.add_mul,Int.mul_assoc]
  omega

theorem Data.impossible (g : Data A Pair L C) (hx : A x) (hu : 0 < u.1)
    (big : band L C u.1 < x.1) (hs : s = 1 ∨ s = -1)
    (pos : 0 < s*determinant u x) (tiny : s*determinant u x * band L C u.1 < x.1) :
    False := by
  obtain ⟨p,q,pair,up,lo,lp,bp,lq,bq⟩ := g.near_pair hx hu pos
  have h := Int.mul_pos (show (0:Int) < L by have := g.hL; omega) hu
  have hX : 0 < x.1 := by omega
  have side1 := left_of_ray hX hu up pos bp tiny
  have side2 := right_of_ray hX hu (show 0 < q.1 by omega) lo pos
  have first (z : Site) : dot (1,0) z = z.1 := by simp [dot]
  obtain ⟨ap,aq⟩ := g.enter (e:=(1,0)) hx pair (by rw [first]; omega)
    (by rw [first,first]; omega) (by rw [first]; omega) (by rw [first,first]; omega)
    (opposed hs side1 side2)
  exact g.no_midpoint ap aq hu up lo lp lq

theorem Data.exact_false (g : Data A Pair L C) (hx : A x) (hu : 0 < u.1)
    (big : band L C u.1 < x.1) (zero : determinant x u = 0) : False := by
  have h := Int.mul_pos (show (0:Int) < L by have := g.hL; omega) hu
  have := band_lower L C hu
  have ne : u ≠ O := by intro e; rw [e] at hu; exact Int.lt_irrefl _ hu
  refine g.avoid hx hx ne (Int.le_of_lt h) (Int.le_refl 0) (k:=x.1) (by omega) (by omega) ?_
  rw [times_zero,shift_O]
  apply Prod.ext
  · simp only [times]; grind
  · have := congrArg (fun z => (L:Int)*z) zero
    simp only [times,determinant] at *
    grind

theorem Data.gap (g : Data A Pair L C) (hx : A x) (hu : 0 < u.1)
    (big : band L C u.1 < x.1) :
    x.1 ≤ ↑(determinant x u).natAbs * band L C u.1 := by
  have ne : determinant x u ≠ 0 := g.exact_false hx hu big
  have opp : determinant u x = -determinant x u := by simp only [determinant]; grind
  have ex : ∃ s : Int, (s=1 ∨ s= -1) ∧ s*determinant u x = ↑(determinant x u).natAbs := by
    by_cases h : determinant x u < 0
    · exact ⟨1,Or.inl rfl,by omega⟩
    exact ⟨-1,Or.inr rfl,by omega⟩
  obtain ⟨s,hs,eq⟩ := ex
  rw [← eq]
  exact Int.le_of_not_gt (g.impossible hx hu big hs (by omega))

end Arena.Alt.Radius
