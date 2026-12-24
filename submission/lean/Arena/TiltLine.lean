import Arena.TiltSimple
import Arena.FiniteLine
import Arena.AltSolveAxis

/-! In dimension one, the end rates need only bound integer mates and
the two selected slopes. We do not assume a bound on all linked
increments by the end rates. -/
namespace Arena.Slope

open Arena.Point

structure Bar (b : Field) (f : Face) : Prop where
  zero : f.m = 0
  high : TopRate b f.p f.q f.t f.hi 1
  low : TopRate b f.p f.q (neg f.t) (-f.lo) 1
  line : ∀ w, Linked b f.p f.q w → dot w f.t = 0
  ends : ∀ hi, Linked b f.p f.q (segSlope f hi)

variable {b : Field} {f : Face} {hi : Bool} {v X : Site} {p q D L R : Nat}
  {F d G : Signed} {k : Int}

theorem Bar.reverse (r : Bar b f) : Bar b (backFace f) := by
  refine ⟨r.zero,r.low,?_,?_,?_⟩
  · change TopRate b f.p f.q (neg (neg f.t)) (- -f.hi) 1
    rw [Int.neg_neg,show neg (neg f.t) = f.t by simp [neg]]
    exact r.high
  · intro w lw
    have := r.line w lw
    change dot w (neg f.t) = 0
    simp only [dot,neg,Int.mul_neg] at this ⊢
    omega
  · intro hi
    rw [back_slope]
    exact r.ends _

theorem Bar.anchor (r : Bar b f) (a : Along f v k) : Anchor b f.p f.q v k := by
  intro i
  by_cases pos : 0 ≤ determinant f.t i
  · have e : dot v i - k*dot (segSlope f true) i ≤ 0 := by
      rw [(segSlope_rim r.zero true).form a.touch]
      exact Int.mul_nonpos_of_nonneg_of_nonpos pos (show dot v f.s - k*f.hi ≤ 0 by
        have := a.hi; omega)
    exact ⟨_,r.ends true,by omega⟩
  · have e : dot v i - k*dot (segSlope f false) i ≤ 0 := by
      rw [(segSlope_rim r.zero false).form a.touch,Int.mul_comm]
      exact Int.mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ dot v f.s - k*f.lo by
        have := a.lo; omega) (by omega)
    exact ⟨_,r.ends false,by omega⟩

theorem Bar.no_exit (r : Bar b f) (a : Along f v k) (af : Affine f.p f.q v F)
    (out : f.Perturb b F k (fun _ => True) 1) : False := by
  obtain ⟨l,w,c,pl,vl,lf,hc,mw,gt⟩ := out
  have above : c*f.m < dot w f.t := by omega
  obtain ⟨z,mz,hz⟩ := mw.integer_outside f.hp f.hq pl hc above
  have valid : Valid b l := fun x => vl x trivial
  have low := r.low.2.2.1.flip
  rw [Int.neg_neg] at low
  have eq : dot v f.t = 0 := by rw [a.touch,r.zero,Int.mul_zero]
  have ag := af
  rw [normal_decomp f.orientation eq] at ag
  have rr : Rate f.p f.q f.t (fun x => Alt.Face.ceil k (F x)) (dot v f.s) k :=
    Near.ceil (ag.rate f.hp f.hq) a.pos
  have acc : Accessible b f.p f.q z := by
    obtain ⟨G,az,lz⟩ := mz
    exact ⟨G,az,low.to_local r.high.2.2.1 f.hp f.hq rr (by decide) (by decide) a.pos
      (by rw [Int.mul_one,Int.mul_comm]; exact a.lo)
      (by rw [Int.mul_one,Int.mul_comm]; exact a.hi) (lf.ceil a.pos) lz valid⟩
  have h := r.line z ((r.anchor a).push a.pos pl valid ⟨F,af,lf⟩ mz acc)
  rw [h,r.zero] at hz
  omega

theorem Bar.face (r : Bar b f) (u : Setting b f.p f.q D d) (L : Nat) :
    f.faceTest b L = true := by
  apply Alt.Face.faceTest_zero u.per u.stable u.grad r.zero r.high r.low
    (by rw [Int.one_mul]; exact Int.le_refl _) (by rw [Int.one_mul]; exact Int.le_refl _)
  rintro c _ _ ⟨v,F,k,hk,af,touch,lo,up,out,_⟩
  exact r.no_exit ⟨hk,touch,lo,up⟩ af out

theorem Bar.block (r : Bar b f) (hi : Bool) (ag : Affine f.p f.q (segSlope f hi) G) :
    ¬TotalOffer (res b G) f.p f.q f.axisZ (faceAxis f hi) false := by
  intro offer
  obtain ⟨w,M,F,near,af,out,_⟩ := total_tilt (segSlope_rim r.zero hi) (side_axis_pos _) ag offer
  exact r.no_exit near.1 af out

theorem Bar.rate (r : Bar b f) (hi : Bool) :
    TopRate b f.p f.q (bandIndex f hi) (orient hi * Point.EndRate f hi) 1 := by
  cases hi
  · simp only [bandIndex,orient,Point.EndRate,Bool.false_eq_true,ite_false,Int.neg_mul,Int.one_mul]
    exact r.low
  · simp only [bandIndex,orient,Point.EndRate,ite_true,Int.one_mul]
    exact r.high

theorem Bar.side (r : Bar b f) (u : Setting b f.p f.q D d)
    (s : Segment p q R f) (hi : Bool) : Alt.sideOK b f hi = true := by
  have h := segSlope_rim r.zero hi
  by_cases ne : segSlope f hi = O
  · rw [ne] at h
    exact h.side_of_zero u r.line r.zero (r.rate hi)
  apply h.side_of_band u (r.ends hi) r.line r.zero (Alt.segSlope_strict s ne) (r.rate hi)
  · exact fun _ ha => r.block _ ha.1
  · intro G ha
    have ag : Affine (backFace f).p (backFace f).q (segSlope (backFace f) (!hi)) G := by
      rw [back_slope,Bool.not_not]
      exact ha.1
    have no := r.reverse.block (!hi) ag
    rw [back_axis,back_transverse,Bool.not_not] at no
    exact no

theorem Setting.segment_pass (u : Setting b p q D d) (thin : ¬ HasArea b p q)
    (nonzero : ∃ v, Linked b p q v ∧ v ≠ O) :
    Alt.segmentOK b p q (budgetRadius p q) = true := by
  obtain ⟨f,s,h,l,line,ends⟩ := u.segment_linked thin nonzero
  have r : Bar b f := ⟨s.zero,h,l,line,ends⟩
  have uf : Setting b f.p f.q D d := by rw [s.grid.1,s.grid.2]; exact u
  exact segmentScan_iff.mpr ⟨f,s,r.face uf _,r.reverse.face uf _,r.side uf s⟩

end Arena.Slope
