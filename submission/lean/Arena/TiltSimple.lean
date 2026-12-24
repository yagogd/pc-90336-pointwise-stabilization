import Arena.TiltOffer
import Arena.PointNullSide
import Arena.FiniteLineFacet

/-! A single offer at a nonzero endpoint already suffices when the
whole interval from zero to the endpoint is attained on cylinders. -/
namespace Arena.Slope

open Arena.Point

structure Single (b : Field) (f : Face) (hi : Bool) : Prop where
  zero : f.m = 0
  pos : if hi then 0 < f.hi else f.lo < 0
  top : TopRate b f.p f.q (bandIndex f hi) (orient hi * Point.EndRate f hi) 1

variable {b : Field} {f g : Face} {V : List Site} {hi : Bool} {v w X : Site}
  {D L : Nat} {d G : Signed} {M : Int}

theorem NearEnd.middle (u : Setting b f.p f.q D d)
    (near : NearEnd f w M hi) (sg : Single b f hi)
    (af : Affine f.p f.q w G) (out : f.Perturb b G M (fun _ => True) 1) :
    Local b (fun x => Alt.Face.ceil M (G x)) := by
  obtain ⟨l,_,_,_,vl,lf,_⟩ := out
  have eq : dot w f.t = 0 := by rw [near.1.touch,sg.zero,Int.mul_zero]
  have ag := af
  rw [face_increment f hi eq] at ag
  have rr : Rate f.p f.q (bandIndex f hi) (fun x => Alt.Face.ceil M (G x))
      (orient hi * dot w f.s) M := Near.ceil (ag.rate f.hp f.hq) near.1.pos
  have cyl : Cyl (lattice f.p f.q (bandIndex f hi)) (fun x => Alt.Face.ceil M (G x)) := by
    intro x; dsimp only; rw [ag.normal_cyl]
  have lt : orient hi * dot w f.s < orient hi * Point.EndRate f hi * M := by
    rw [Int.mul_comm _ M]
    cases hi
    · simp [orient,Point.EndRate,Int.mul_neg]; exact near.1.lo
    · simp [orient,Point.EndRate]; exact near.1.hi
  exact ((attain_zero u.stable f.p f.q (bandIndex f hi) 1).middle sg.top.2.2.1
    f.hp f.hq ((lf.ceil near.1.pos).good (fun x => vl x trivial)) cyl rr (by decide)
    (by decide) near.1.pos (by rw [Int.zero_mul,Int.mul_one]; exact near.positive sg.pos near.2.1)
    (by rwa [Int.mul_one])).local

theorem block_simple (u : Setting b f.p f.q D d) (plane : HasPlane V)
    (mem : LinkedList b f.p f.q V) (fa : Facet V f) (rim : Point.Rim f hi v)
    (tx : 0 < dot X f.T) (sg : Single b f hi) (ag : Affine f.p f.q v G) :
    ¬TotalOffer (res b G) f.p f.q X (faceAxis f hi) false := by
  intro offer
  obtain ⟨w,M,F,near,af,out,_⟩ := total_tilt rim tx ag offer
  have a := near.1
  have xp := fa.exposed plane mem a.pos a.touch a.lo a.hi
  exact a.no_exit u xp af out (near.middle u sg af out)

theorem face_complete (u : Setting b f.p f.q D d) (plane : HasPlane V)
    (mem : LinkedList b f.p f.q V) (fa : Facet V f) (L : Nat) :
    f.faceTest b L = true := by
  by_cases hm : f.m = 0
  · obtain ⟨n,k,up⟩ := f.checked_frame.top_exists u.stable u.per u.grad
    obtain ⟨m,j,low⟩ := f.checked_reverse.top_exists u.stable u.per u.grad
    obtain ⟨hu,hl⟩ := u.facet_rates mem plane fa hm up low
    exact Alt.Face.faceTest_zero u.per u.stable u.grad hm up low hu hl
      (fun c e e' => no_face_violation u plane mem fa (Spans.of_top up low e e'))
  · exact Alt.Face.faceTest_positive u.per (by have := f.nonneg; omega)
      (fun _ => no_face_violation u plane mem fa (fun e => False.elim (hm e)))

theorem rim_nonzero (zero : f.m = 0) (rim : Point.Rim f hi v) (ne : v ≠ O) :
    Point.EndRate f hi ≠ 0 := by
  intro h
  have eq := rim.increment zero
  rw [h,Int.mul_zero,times_zero] at eq
  exact ne eq

theorem axis_complete (u : Setting b f.p f.q D d) (plane : HasPlane V)
    (mem : LinkedList b f.p f.q V) (fa : Facet V f) (rim : Point.Rim f hi v)
    (ne : v ≠ O) : f.doubleTest b hi = true ∨ Single b f hi := by
  by_cases hm : f.m = 0
  · obtain ⟨n,k,up⟩ := f.checked_frame.top_exists u.stable u.per u.grad
    obtain ⟨m,j,low⟩ := f.checked_reverse.top_exists u.stable u.per u.grad
    obtain ⟨hu,hl⟩ := u.facet_rates mem plane fa hm up low
    by_cases h : if hi then n < k*f.hi else m < j*(-f.lo)
    · exact .inl (Alt.Face.doubleTest_zero u.per u.stable u.grad hm up low hu hl h)
    have nz := rim_nonzero hm rim ne
    have bd := fa.range O plane.1 (by rw [dot_symm,dot_zero,hm])
    rw [dot_symm O,dot_zero] at bd
    right
    cases hi
    · change ¬ m < j*(-f.lo) at h
      change f.lo ≠ 0 at nz
      refine ⟨hm,show f.lo < 0 by omega,?_⟩
      simp only [bandIndex,orient,Point.EndRate,Bool.false_eq_true,ite_false,Int.neg_mul,Int.one_mul]
      exact low.same (by omega) (by decide) (by rw [Int.mul_one,Int.mul_comm]; omega)
    · change ¬ n < k*f.hi at h
      change f.hi ≠ 0 at nz
      refine ⟨hm,show 0 < f.hi by omega,?_⟩
      simp only [bandIndex,orient,Point.EndRate,ite_true,Int.one_mul]
      exact up.same (by omega) (by decide) (by rw [Int.mul_one,Int.mul_comm]; omega)
  · exact .inl (Alt.Face.doubleTest_positive _ _ (by have := f.nonneg; omega))

end Arena.Slope
