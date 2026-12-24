import Arena.FiniteLinePass
import Arena.PointSegment

/-! A zero-height face bounds both maximal cylinder rates. If a
maximal rate overshoots, then the end of the face must allow a pass.
All integral members of the outgoing template are linked, so its
larger rational member would belong to the same face as well. -/

namespace Arena.Slope

variable {b : Field} {p q D : Nat} {t s v : Site} {n k m j : Int} {d : Signed}
  {V : List Site} {f : Point.Face}

theorem Anchor.in_hull (h : Anchor b p q v k)
    (mem : ∀ w, w ∈ V ↔ Linked b p q w) : Point.InHull V v k := by
  intro i
  obtain ⟨w,link,le⟩ := h i
  exact ⟨w,(mem w).mpr link,le⟩

theorem Setting.rate_bound (u : Setting b p q D d)
    (fr : Frame p q t s) (hn : 0 ≤ n) (base : Linked b p q (times n (normal t)))
    (bound : ∀ a c, 0 < c → Anchor b p q (times a (normal t)) c → a ≤ c*n)
    (top : TopRate b p q t m k) : m ≤ k*n := by
  apply Int.le_of_not_gt
  intro big
  have gap : n*k < m*1 := by rw [Int.mul_comm n k]; omega
  have pass : Pass b p q t n 1 := by
    apply Classical.byContradiction
    intro stop
    have le := (fr.rise u.per hn (by decide) D stop).top u.grad fr (by decide)
      top.2.1 top.2.2.1
    exact Int.not_le_of_gt gap le
  obtain ⟨a,c,l,pl,_,hc,_,step,_,out,_,all⟩ :=
    pass.linked_below u.stable u.hp u.hq (by decide) hn top.2.1 gap top.2.2.1 base.anchor
  have inside : Anchor b p q (times a (normal t)) c := by
    intro i
    obtain ⟨w,mw,ge⟩ := out.integer_ge u.hp u.hq pl hc i
    exact ⟨w,all w mw,ge⟩
  have le := bound a c hc inside
  rw [Int.mul_comm c n] at le
  omega

theorem Setting.facet_rates (u : Setting b f.p f.q D d)
    (mem : ∀ w, w ∈ V ↔ Linked b f.p f.q w)
    (plane : Point.HasPlane V) (fa : Point.Facet V f) (hm : f.m = 0)
    (up : TopRate b f.p f.q f.t n k)
    (low : TopRate b f.p f.q (Point.neg f.t) m j) :
    n ≤ k*f.hi ∧ m ≤ j*(-f.lo) := by
  have bounds := fa.range O plane.1 (by rw [dot_symm,dot_zero,hm])
  rw [dot_symm O,dot_zero] at bounds
  have ends (hi : Bool) : Linked b f.p f.q (Point.segSlope f hi) := by
    obtain ⟨w,hw,r⟩ := fa.ends hi
    rw [← Point.segSlope_unique hm r]
    exact (mem w).mp hw
  constructor
  · refine u.rate_bound ⟨u.hp,u.hq,f.orientation⟩ bounds.2 (ends true) ?_ up
    intro a c hc anchor
    have touch : dot (times a (normal f.t)) f.t = c*f.m := by
      rw [dot_left,normal_orthogonal,hm,Int.mul_zero,Int.mul_zero]
    have le := (fa.interval hc (anchor.in_hull mem) touch).2
    rwa [dot_left,normal_dot,f.orientation,Int.mul_one] at le
  · have det : determinant (Point.neg f.t) (Point.neg f.s) = 1 := by
      simpa only [determinant,Point.neg,Int.neg_mul_neg] using f.orientation
    have flip (a : Int) : times a (normal (Point.neg f.t)) = times (-a) (normal f.t) := by
      simp [normal,times,Point.neg,Int.neg_mul,Int.mul_neg]
    refine u.rate_bound ⟨u.hp,u.hq,det⟩ (by omega) ?_ ?_ low
    · rw [flip,Int.neg_neg]; exact ends false
    intro a c hc anchor
    rw [flip] at anchor
    have touch : dot (times (-a) (normal f.t)) f.t = c*f.m := by
      rw [dot_left,normal_orthogonal,hm,Int.mul_zero,Int.mul_zero]
    have le := (fa.interval hc (anchor.in_hull mem) touch).1
    rw [dot_left,normal_dot,f.orientation,Int.mul_one] at le
    rw [Int.mul_neg]
    omega

end Arena.Slope
