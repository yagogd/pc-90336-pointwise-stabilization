import Arena.AltRadiusCore

/-! Sliding a crossing cell by a lattice multiple. Both endpoints can
be placed in the same explicitly bounded strip beyond L times u. -/
namespace Arena.Alt.Radius
open Arena.Slope

variable {A : Site → Prop} {Pair : Site → Site → Prop} {L C : Nat}
  {x p q u : Site} {s : Int}

def test (u : Site) (s : Int) := times s (-u.2,u.1)

theorem test_dot (u : Site) (s : Int) (z : Site) :
    dot (test u s) z = s * determinant u z := by
  simp only [dot,determinant,test,times]
  grind

theorem test_slide (u : Site) (s a r : Int) (p : Site) :
    dot (test u s) (shift p (times a (times r u))) = dot (test u s) p := by
  rw [dot_shift,dot_times,dot_times,test_dot u s u]
  simp [determinant,Int.mul_comm]

private theorem place (a w C : Int) (hw : 0 < w) :
    ∃ r : Int, w+C < a+w*r ∧ a+w*r ≤ 2*w+C := by
  let d := a-(w+C+1)
  have := Int.emod_add_mul_ediv d w
  have := Int.emod_lt_of_pos d hw
  have := Int.emod_nonneg d (Int.ne_of_gt hw)
  refine ⟨-(d/w),?_⟩
  rw [Int.mul_neg]
  unfold d at *
  omega

theorem Data.near_pair (g : Data A Pair L C) (hx : A x)
    (hu : 0 < u.1) (pos : 0 < s*determinant u x) :
    ∃ p q, Pair p q ∧ 0 < s*determinant u p ∧ s*determinant u q ≤ 0 ∧
      (L:Int)*u.1 < p.1 ∧ p.1 ≤ band L C u.1 ∧ (L:Int)*u.1 < q.1 ∧ q.1 ≤ band L C u.1 := by
  obtain ⟨p,q,hp,up,lo⟩ := g.cross (t:=test u s) hx (by rwa [test_dot])
  have hw := Int.mul_pos (show (0:Int) < L by have := g.hL; omega) hu
  obtain ⟨r,low,high⟩ := place q.1 _ C hw
  let z := times (L:Int) (times r u)
  have eq : z.1 = (L:Int)*u.1*r := by simp only [z,times]; grind
  have h := g.slide hp (times r u)
  refine ⟨shift p z,shift q z,h,?_,?_,?_⟩
  · rw [←test_dot]
    unfold z
    rwa [test_slide]
  · rw [←test_dot]
    exact Int.le_trans (Int.le_of_eq (test_slide u s L r q)) lo
  have width : 2*((L:Int)*u.1)+2*C ≤ band L C u.1 := by
    have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ u.1 from hu) (Int.natCast_nonneg C)
    rw [Int.mul_one] at this
    rw [band,Int.add_mul,Int.add_mul,Int.mul_assoc]
    omega
  have hgap := (g.diameter hp).1
  simp only [vec] at hgap
  simp only [shift,eq]
  omega

theorem Data.no_midpoint (g : Data A Pair L C) (hp : A p) (hq : A q)
    (hu : 0 < u.1) (up : 0 < s*determinant u p) (lo : s*determinant u q ≤ 0)
    (lp : (L:Int)*u.1 < p.1) (lq : (L:Int)*u.1 < q.1) : False := by
  let a := -(s*determinant u q)
  let b := s*determinant u p
  let w := (L:Int)*u.1
  let k := a*p.1 + b*q.1
  have hw : 0 < w := Int.mul_pos (show (0:Int) < L by have := g.hL; omega) hu
  have ha : 0 ≤ a := by unfold a; omega
  have hb : 0 < b := up
  have ne : u ≠ O := by intro e; rw [e] at hu; exact Int.lt_irrefl _ hu
  have aw := Int.mul_nonneg ha (Int.le_of_lt hw)
  have bw := Int.mul_pos hb hw
  have le : a*w + b*w ≤ k :=
    Int.add_le_add (Int.mul_le_mul_of_nonneg_left (Int.le_of_lt lp) ha)
      (Int.mul_le_mul_of_nonneg_left (Int.le_of_lt lq) (Int.le_of_lt hb))
  refine g.avoid hp hq ne aw (Int.le_of_lt bw) le (by omega) ?_
  apply Prod.ext
  · simp only [k,w,shift,times]; grind
  · simp only [a,b,k,w,shift,times,determinant]; grind

end Arena.Alt.Radius
