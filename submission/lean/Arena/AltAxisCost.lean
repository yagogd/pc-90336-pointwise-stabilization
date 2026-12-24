import Arena.PointVertex

/-! Exact costs in physical coordinates. At a positive-cost endpoint a
single coordinate is already coercive. At zero cost, the signed height of
the transverse endpoint determines the other coordinate. -/
namespace Arena.Point
open Arena.Slope

variable {V : List Site} {f g : Face} {hi : Bool} {v X : Site} {a : Signed}

theorem Rim.side_cost (r : Rim f hi v) (hm : f.m = 0) (x : Site) :
    dot (liftSlope f.p f.q v) x = (orient hi * EndRate f hi) * dot (faceAxis f hi) x := by
  rw [lift_pairing,det_expand f.orientation v,r.1,hm,Int.mul_zero,Int.zero_add,r.2,
    faceAxis_eval]
  cases hi <;> simp only [orient,Bool.false_eq_true,ite_false,ite_true] <;> grind

theorem Rim.side_gain (r : Rim f hi v) (hm : f.m = 0)
    (pos : if hi then 0 < f.hi else f.lo < 0) {x : Site} (hx : Side (faceAxis f hi) 0 x) :
    projection (faceAxis f hi) x ≤ dot (liftSlope f.p f.q v) x := by
  have large : 1 ≤ orient hi * EndRate f hi := by
    cases hi <;> simp [orient,EndRate] at pos ⊢ <;> omega
  have h := Int.mul_le_mul_of_nonneg_right large (show 0 ≤ dot (faceAxis f hi) x from hx)
  rw [Int.one_mul] at h
  rw [r.side_cost hm]
  exact h

theorem Rim.side_lower (r : Rim f hi v) (aff : Affine f.p f.q v a) (hm : f.m = 0)
    (pos : if hi then 0 < f.hi else f.lo < 0) : Lower (Side (faceAxis f hi)) a :=
  affine_lower f.hp f.hq aff (fun _ hx => Int.le_trans hx (r.side_gain hm pos hx))

theorem Rim.side_coercive (r : Rim f hi v) (aff : Affine f.p f.q v a) (hm : f.m = 0)
    (pos : if hi then 0 < f.hi else f.lo < 0) :
    Coercive (Side (faceAxis f hi)) a (faceAxis f hi) := by
  apply affine_coercive f.hp f.hq aff 1
  intro x hx
  simpa only [Int.natCast_one,Int.one_mul] using r.side_gain hm pos hx

theorem Rim.simple_coercive (r : Rim f hi v) (aff : Affine f.p f.q v a) (hm : f.m = 0)
    (pos : if hi then 0 < f.hi else f.lo < 0) (X : Site) :
    Coercive (Cone X (faceAxis f hi)) a (faceAxis f hi) := by
  intro M
  exact (r.side_coercive aff hm pos M).mono (fun _ h => ⟨h.1.2,h.2⟩)

theorem Vertex.cost (h : Vertex V f g v hi) (x : Site) :
    (orient hi * determinant f.t g.t)*dot (liftSlope f.p f.q v) x =
      projection (faceAxis g (!hi)) x * f.m + projection (faceAxis f hi) x * g.m := by
  change _ = dot (faceAxis g (!hi)) x * f.m + dot (faceAxis f hi) x * g.m
  rw [lift_pairing,h.expand,faceAxis_eval,faceAxis_eval,h.grid.1,h.grid.2,h.rim.1,h.rim'.1]

theorem Vertex.lower (h : Vertex V f g v hi) (aff : Affine f.p f.q v a) :
    Lower (Cone (faceAxis g (!hi)) (faceAxis f hi)) a := by
  apply affine_lower f.hp f.hq aff
  intro x hx
  apply Int.le_of_mul_le_mul_left _ h.angle
  rw [h.cost,Int.mul_zero]
  exact Int.add_nonneg (Int.mul_nonneg hx.1 f.nonneg) (Int.mul_nonneg hx.2 g.nonneg)

theorem Vertex.coercive (h : Vertex V f g v hi) (aff : Affine f.p f.q v a) (hm : 0 < f.m) :
    Coercive (Cone (faceAxis g (!hi)) (faceAxis f hi)) a (faceAxis g (!hi)) := by
  apply affine_coercive f.hp f.hq aff (orient hi*determinant f.t g.t).natAbs
  intro x hx
  have h' := Int.mul_le_mul_of_nonneg_left (show 1 ≤ f.m by omega) hx.1
  rw [Int.mul_one] at h'
  have := Int.mul_nonneg hx.2 g.nonneg
  rw [show ((orient hi*determinant f.t g.t).natAbs:Int) = orient hi*determinant f.t g.t by
    have := h.angle; omega,h.cost]
  omega

end Arena.Point
