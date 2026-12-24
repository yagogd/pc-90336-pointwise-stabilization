import Arena.AltTraceCorners

/-! The selected rays carry exact traces, have null support and are
separated from each other. In the reverse direction, all fixed-width
strips are coercive. -/
namespace Arena.Alt.Trace
open Arena.Point Arena.Slope Arena.Pinned

variable {b : Field} {a F : Signed} {V : List Site} {p q B : Nat} {f g : Face}
    {rs : Rays} {X Y v : Site} {hi : Bool}

theorem null_t (gr : OnGrid p q f) (fa : Facet V f) (hm : f.m = 0) :
    Null (lifted p q V) f.T := by
  intro u hu
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
  change dot (liftSlope p q v) (lattice f.p f.q f.t) ≤ 0
  rw [← gr.1,← gr.2,lift_lattice]
  exact Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt f.area_pos)
    (by have := fa.top v hv; omega)

theorem spec_t (per : Axial b p q) (aff : Affine p q O a) (gr : OnGrid p q f)
    (fa : Facet V f) (hm : f.m = 0) (hi : Bool) :
    RaySpec b a (lifted p q V) f.T (faceAxis f hi) := by
  rw [← gr.1,← gr.2] at per aff
  exact ⟨per.period f.t.1 f.t.2,aff.cyl (dot_origin _),tangent_det _ _,
    faceAxis_null _ _,null_t gr fa hm⟩

theorem FanRays.admissible (fan : FanRays p q V rs) (per : Axial b p q)
    (aff : Affine p q O a) : AdmissibleRays b a (lifted p q V) rs := by
  intro r hr
  cases fan with
  | none _ => simp at hr
  | edge f gr _ fa hm _ _ =>
    rw [List.mem_singleton.mp hr]
    exact spec_t per aff gr fa hm _
  | corner f g gr _ _ vert =>
    rcases List.mem_cons.mp hr with rfl|e
    · exact spec_t per aff gr vert.first (vert.rim.1.symm.trans (dot_origin _)) _
    rw [List.mem_singleton.mp e]
    have gg : OnGrid p q g := ⟨vert.grid.1.trans gr.1,vert.grid.2.trans gr.2⟩
    exact spec_t per aff gg vert.second (vert.rim'.1.symm.trans (dot_origin _)) _

theorem separate_corner (vert : Vertex V f g O false) :
    let rs := [(f.T,faceAxis f true),(g.T,faceAxis g false)]
    Separate rs f.T (faceAxis f true) ∧ Separate rs g.T (faceAxis g false) := by
  intro rs
  constructor
  · intro r hr
    rcases List.mem_cons.mp hr with rfl|e
    · exact .inl rfl
    rw [List.mem_singleton.mp e]
    refine .inr ?_
    change projection (faceAxis g false) f.T ≠ 0
    rw [show faceAxis g false = _ from axis_flip g true,projection_neg]
    have : 0 < projection (faceAxis g true) f.T := vert.tangent
    omega
  · intro r hr
    rcases List.mem_cons.mp hr with rfl|e
    · refine .inr ?_
      change projection (faceAxis f true) g.T ≠ 0
      rw [show faceAxis f true = _ from axis_flip f false,projection_neg]
      have : 0 < projection (faceAxis f false) g.T := vert.tangent'
      omega
    rw [List.mem_singleton.mp e]
    exact .inl rfl

theorem neg_argument (Y X : Site) : projection Y (neg X) = -projection Y X := by
  simp only [projection,neg,Int.mul_neg]
  omega

theorem near_eval (near : NearHull p q V F B) (hp : 0 < p) (hq : 0 < q)
    (hv : v ∈ V) (x : Site) (K : Int)
    (large : (p:Int)*q*K+B ≤ dot (liftSlope p q v) x) : K ≤ F x := by
  have cmp := lift_ge (p:=p) (q:=q) hv x
  have := near x
  exact Int.le_of_mul_le_mul_left (by omega)
    (show (0:Int) < p*q from Int.mul_pos (by omega) (by omega))

theorem rear_t (pl : HasPlane V) (near : NearHull p q V F B) (gr : OnGrid p q f)
    (fa : Facet V f) (hm : f.m = 0) (hi : Bool) : Rear F f.T (faceAxis f hi) := by
  obtain ⟨v,hv,less⟩ := strict_t pl fa hm
  have det : determinant (neg f.T) (faceAxis f hi) ≠ 0 := by
    have := tangent_det f hi
    simp only [determinant,neg,Int.neg_mul] at this ⊢
    omega
  have orth : projection (faceAxis f hi) (neg f.T) = 0 := by
    rw [neg_argument,show projection _ _ = _ from faceAxis_null f hi,Int.neg_zero]
  have slope : 0 < projection (liftSlope p q v) (neg f.T) := by
    rw [neg_argument]
    change 0 < -dot _ (lattice f.p f.q f.t)
    rw [← gr.1,← gr.2,lift_lattice]
    have h := Int.mul_pos f.area_pos (show 0 < -dot v f.t by omega)
    rwa [Int.mul_neg] at h
  have pos : 0 < projection (neg f.T) (neg f.T) := self_pos (neg_ne (tangent_ne f))
  intro A K
  obtain ⟨T,ev⟩ := forward_eval det orth pos slope A ((p:Int)*q*K+B)
  refine ⟨T,?_⟩
  intro x low high
  exact near_eval near (by rw [← gr.1]; exact f.hp) (by rw [← gr.2]; exact f.hq) hv x K
    (ev x low (by rw [projection_neg]; omega))

theorem high_t (near : NearHull p q V F B) (gr : OnGrid p q f) (hv : v ∈ V)
    (r : Point.Rim f hi v) (hm : f.m = 0) (pos : if hi then 0 < f.hi else f.lo < 0) :
    High F (faceAxis f hi) := by
  intro K
  refine ⟨((p:Int)*q*K+B).natAbs,?_⟩
  intro x hx
  have h := r.side_gain hm pos (x:=x) (by unfold Side; omega)
  rw [gr.1,gr.2] at h
  exact near_eval near (by rw [← gr.1]; exact f.hp) (by rw [← gr.2]; exact f.hq)
    hv x K (by omega)

#print axioms FanRays.admissible
#print axioms rear_t
end Arena.Alt.Trace
