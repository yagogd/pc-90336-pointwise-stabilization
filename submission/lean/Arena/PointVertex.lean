import Arena.PointNeighbor

/-!
Physical cones of a pair of adjacent oriented faces. The sign of a
transverse form is fixed by the endpoint, without a choice of scaling.
-/
namespace Arena.Point

open Arena.Slope

def faceAxis (f : Face) (hi : Bool) : Site :=
  liftSlope f.p f.q (times (orient hi) (Slope.normal f.t))

structure Vertex (V : List Site) (f g : Face) (v : Site) (hi : Bool) : Prop where
  grid : OnGrid f.p f.q g
  first : Facet V f
  second : Facet V g
  mem : v ∈ V
  rim : Rim f hi v
  rim' : Rim g (!hi) v
  angle : 0 < orient hi * determinant f.t g.t

variable {V : List Site} {f g : Face} {p q R : Nat} {hi : Bool}
    {x y u v w t s : Site} {k : Int}

theorem lift_pairing (p q : Nat) (v x : Site) :
    dot (liftSlope p q v) x = dot v (liftSlope p q x) := by
  simp only [dot,liftSlope]
  grind

theorem faceAxis_eval (f : Face) (hi : Bool) (x : Site) :
    dot (faceAxis f hi) x = orient hi * determinant f.t (liftSlope f.p f.q x) := by
  rw [faceAxis,lift_pairing,dot_left,normal_dot]

theorem faceAxis_period (f : Face) (hi : Bool) (t : Site) :
    dot (faceAxis f hi) (lattice f.p f.q t) = f.area * (orient hi * determinant f.t t) := by
  rw [faceAxis,lift_lattice,dot_left,normal_dot]
  rfl

theorem faceAxis_null (f : Face) (hi : Bool) : dot (faceAxis f hi) f.T = 0 := by
  rw [Alt.Face.T,faceAxis_period,show determinant f.t f.t = 0 by
    simp [determinant,Int.mul_comm],Int.mul_zero,Int.mul_zero]

theorem faceAxis_sign (f : Face) (hi : Bool) :
    if hi then 0 < dot (faceAxis f hi) f.S' else dot (faceAxis f hi) f.S' < 0 := by
  have := f.area_pos
  rw [Alt.Face.S',faceAxis_period,f.orientation,Int.mul_one]
  cases hi <;> simp [orient,Int.mul_neg] <;> omega

theorem pair_det (X Y t s : Site) :
    determinant X Y * determinant t s = dot X t * dot Y s - dot X s * dot Y t := by
  simp only [determinant,dot]
  grind

theorem axis_independent (f : Face) (hi : Bool) (pos : 0 < dot x f.T) :
    determinant x (faceAxis f hi) ≠ 0 := by
  intro bad
  have e := pair_det x (faceAxis f hi) f.T f.S'
  rw [bad,faceAxis_null,Int.mul_zero,Int.zero_mul,Int.sub_zero] at e
  have low := (Int.mul_eq_zero.mp e.symm).resolve_left (Int.ne_of_gt pos)
  have := faceAxis_sign f hi
  rw [low] at this
  split at this <;> omega

theorem Vertex.swap (h : Vertex V f g v hi) : Vertex V g f v (!hi) := by
  refine ⟨⟨h.grid.1.symm,h.grid.2.symm⟩,h.second,h.first,h.mem,h.rim',?_,?_⟩
  · rw [Bool.not_not]
    exact h.rim
  · rw [orient_flip,det_flip f.t g.t,Int.neg_mul_neg]
    exact h.angle

theorem Vertex.tangent (h : Vertex V f g v hi) : 0 < dot (faceAxis g (!hi)) f.T := by
  rw [Alt.Face.T,← h.grid.1,← h.grid.2,faceAxis_period,orient_flip,
    det_flip f.t g.t,Int.neg_mul_neg]
  exact Int.mul_pos g.area_pos h.angle

theorem Vertex.tangent' (h : Vertex V f g v hi) : 0 < dot (faceAxis f hi) g.T := by
  have a := h.swap.tangent
  rwa [Bool.not_not] at a

theorem Vertex.det (h : Vertex V f g v hi) :
    determinant (faceAxis g (!hi)) (faceAxis f hi) ≠ 0 :=
  axis_independent f hi h.tangent

theorem Facet.sector (h : Facet V f) (r : Rim f hi v) (mx : MaxAt V v x) :
    0 ≤ orient hi * determinant f.t x := by
  obtain ⟨w,hw,r'⟩ := h.ends (!hi)
  have cmp := mx.2 _ hw
  rw [det_expand f.orientation w x,det_expand f.orientation v x,
    r'.1,r.1,r'.2,r.2] at cmp
  apply Int.le_of_mul_le_mul_left _ (show 0 < f.hi-f.lo by have := f.proper; omega)
  rw [Int.mul_zero]
  have e : (f.hi - f.lo) * (orient hi * determinant f.t x) =
      determinant f.t x * EndRate f hi - determinant f.t x * EndRate f (!hi) := by
    cases hi <;> simp [orient,EndRate] <;> grind
  rw [e]
  omega

theorem Vertex.expand (_h : Vertex V f g v hi) (u x : Site) :
    (orient hi * determinant f.t g.t) * dot u x =
      (orient (!hi)*determinant g.t x)*dot u f.t +
      (orient hi*determinant f.t x)*dot u g.t := by
  rw [Int.mul_assoc,det_eval,orient_flip,det_flip x g.t,Int.neg_mul_neg,
    Int.mul_add,Int.mul_assoc,Int.mul_assoc]

theorem Vertex.sector (h : Vertex V f g v hi) :
    MaxAt V v x ↔ 0 ≤ orient (!hi)*determinant g.t x ∧ 0 ≤ orient hi*determinant f.t x := by
  constructor
  · exact fun mx => ⟨h.second.sector h.rim' mx,h.first.sector h.rim mx⟩
  · rintro ⟨a,d⟩
    refine ⟨h.mem,?_⟩
    intro w hw
    apply Int.le_of_mul_le_mul_left _ h.angle
    rw [h.expand,h.expand]
    exact Int.add_le_add (Int.mul_le_mul_of_nonneg_left
      ((h.first.maximal h.mem h.rim).2 w hw) a)
      (Int.mul_le_mul_of_nonneg_left ((h.second.maximal h.mem h.rim').2 w hw) d)

theorem Vertex.cone (h : Vertex V f g v hi) (x : Site) :
    Cone (faceAxis g (!hi)) (faceAxis f hi) 0 x ↔ MaxAt V v (liftSlope f.p f.q x) := by
  change (0 ≤ dot (faceAxis g (!hi)) x ∧ 0 ≤ dot (faceAxis f hi) x) ↔ _
  rw [faceAxis_eval,faceAxis_eval,h.grid.1,h.grid.2,h.sector]

theorem Vertex.outer (h : Vertex V f g v hi) (x : Site)
    (hx : Cone (faceAxis g (!hi)) (faceAxis f hi) 0 x) (w : Site) (hw : w ∈ V) :
    dot (liftSlope f.p f.q w) x ≤ dot (liftSlope f.p f.q v) x := by
  rw [lift_pairing,lift_pairing]
  exact ((h.cone x).mp hx).2 w hw

theorem Vertex.normals (h : Vertex V f g v hi) (t : Site)
    (mx : MaxAt V v t) :
    0 ≤ dot (faceAxis g (!hi)) (lattice f.p f.q t) ∧
    0 ≤ dot (faceAxis f hi) (lattice f.p f.q t) := by
  obtain ⟨a,d⟩ := h.sector.mp mx
  constructor
  · rw [← h.grid.1,← h.grid.2,faceAxis_period]
    exact Int.mul_nonneg (Int.le_of_lt g.area_pos) a
  · rw [faceAxis_period]
    exact Int.mul_nonneg (Int.le_of_lt f.area_pos) d

theorem vertex_speed (f : Face) (small : radius v ≤ R) (x : Site) :
    dot (liftSlope f.p f.q v) x ≤ f.area * ↑(R * radius x) := by
  have xp : f.p ≤ f.p*f.q := by
    have := Nat.mul_le_mul_left f.p f.hq
    simpa only [Nat.mul_one] using this
  have yq : f.q ≤ f.p*f.q := by
    have := Nat.mul_le_mul_right f.q f.hp
    simpa only [Nat.one_mul] using this
  have b : radius (liftSlope f.p f.q v) ≤ f.p*f.q*R := by
    apply Nat.le_trans _ (Nat.mul_le_mul_left (f.p*f.q) small)
    simp only [radius,liftSlope,Int.natAbs_mul,Int.natAbs_natCast,Nat.mul_add]
    rw [Nat.mul_comm v.1.natAbs,Nat.mul_comm v.2.natAbs]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ yq) (Nat.mul_le_mul_right _ xp)
  have e := Nat.le_trans (dot_bound (liftSlope f.p f.q v) x (Nat.le_refl _))
    (Nat.mul_le_mul_right _ b)
  rw [Nat.mul_assoc (f.p*f.q)] at e
  rw [Alt.Face.area,← Int.natCast_mul,← Int.natCast_mul]
  omega

end Arena.Point
