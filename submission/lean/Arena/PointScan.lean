import Arena.PointCandidates

/-!
Quantification over geometry with callbacks for the face and endpoint
tests. The callbacks never depend on the ordering of the candidate list.
-/
namespace Arena.Point

open Arena.Slope

abbrev FaceCheck := Face → Bool
abbrev PairCheck := Face → Face → Site → Bool → Bool
abbrev SideCheck := Face → Bool → Bool

def atEnd (f : Face) (v : Site) (hi : Bool) : Bool :=
  decide (dot v f.t = f.m ∧ dot v f.s = EndRate f hi)

def incident (f g : Face) (v : Site) (hi : Bool) : Bool :=
  atEnd f v hi && atEnd g v (!hi) && decide (0 < orient hi * determinant f.t g.t)

def cornerScan (p q R : Nat) (V : List Site) (C : PairCheck) : Bool :=
  checkFaces p q R V fun f => checkFaces p q R V fun g =>
    V.all fun v => [false,true].all fun hi =>
      whenTrue (incident f g v hi) (C f g v hi)

def polygonScan (p q R : Nat) (F : FaceCheck) (C : PairCheck) : Bool :=
  (options R).any fun V =>
    planeTest V && checkFaces p q R V F && cornerScan p q R V C

structure Accepted (p q R : Nat) (V : List Site) (F : FaceCheck) (C : PairCheck) : Prop where
  faces : ∀ f, OnGrid p q f → Short R f → Facet V f → F f = true
  corners : ∀ f g v hi, OnGrid p q f → Short R f → Short R g → Vertex V f g v hi →
    C f g v hi = true

structure Segment (p q R : Nat) (f : Face) : Prop where
  grid : OnGrid p q f
  t : radius f.t ≤ R
  s : radius f.s ≤ radius f.t + 1
  zero : f.m = 0
  lo : f.lo ≤ 0
  hi : 0 ≤ f.hi
  bound : ∀ hi, radius (segSlope f hi) ≤ R

def segTest (p q R : Nat) (f : Face) : Bool :=
  gridTest p q f &&
    decide (radius f.t ≤ R ∧ radius f.s ≤ radius f.t + 1 ∧ f.m = 0 ∧ f.lo ≤ 0 ∧ 0 ≤ f.hi) &&
    ([false,true].all fun hi => decide (radius (segSlope f hi) ≤ R))

def segmentScan (p q R : Nat) (F : FaceCheck) (S : SideCheck) : Bool :=
  (quadList R).any fun c =>
    let f := readQuad p q c
    segTest p q R f && F f && F (backFace f) && [false,true].all (S f)

variable {V W : List Site} {f g : Face} {p q R : Nat} {hi : Bool}
    {v : Site} {F : FaceCheck} {C : PairCheck} {S : SideCheck}

theorem incident_iff :
    incident f g v hi = true ↔ Rim f hi v ∧ Rim g (!hi) v ∧ 0 < orient hi*determinant f.t g.t := by
  simp only [incident,atEnd,Rim,Bool.and_eq_true,decide_eq_true_eq,and_assoc]

theorem both_bits {P : Bool → Bool} : [false,true].all P = true ↔ ∀ i, P i = true := by
  rw [List.all_eq_true]
  exact ⟨fun h i => h i (by cases i <;> decide),fun h i _ => h i⟩

theorem cornerScan_iff (bound : BoundedList V R) :
    cornerScan p q R V C = true ↔ ∀ f g v hi,
      OnGrid p q f → Short R f → Short R g → Vertex V f g v hi → C f g v hi = true := by
  unfold cornerScan
  rw [checkFaces_iff bound]
  constructor
  · intro test f g v hi grid sf sg vertex
    have gg : OnGrid p q g := ⟨vertex.grid.1.trans grid.1,vertex.grid.2.trans grid.2⟩
    have row := (checkFaces_iff bound).mp (test _ grid sf vertex.first) _ gg sg vertex.second
    have e := both_bits.mp (List.all_eq_true.mp row _ vertex.mem) hi
    exact whenTrue_iff.mp e (incident_iff.mpr ⟨vertex.rim,vertex.rim',vertex.angle⟩)
  · intro test f grid sf first
    apply (checkFaces_iff bound).mpr
    intro g gg sg second
    apply List.all_eq_true.mpr
    intro v hv
    apply both_bits.mpr
    intro hi
    apply whenTrue_iff.mpr
    intro yes
    obtain ⟨a,d,turn⟩ := incident_iff.mp yes
    exact test f g v hi grid sf sg
      ⟨⟨gg.1.trans grid.1.symm,gg.2.trans grid.2.symm⟩,first,second,hv,a,d,turn⟩

theorem polygonScan_iff :
    polygonScan p q R F C = true ↔
      ∃ V, HasPlane V ∧ BoundedList V R ∧ Accepted p q R V F C := by
  simp only [polygonScan,List.any_eq_true,Bool.and_eq_true,planeTest_iff]
  constructor
  · rintro ⟨V,mem,⟨plane,faces⟩,corners⟩
    have bound := option_bound mem
    exact ⟨V,plane,bound,⟨(checkFaces_iff bound).mp faces,(cornerScan_iff bound).mp corners⟩⟩
  · rintro ⟨V,plane,bound,ok⟩
    obtain ⟨U,hu,same⟩ := option_exists bound
    have b := option_bound hu
    exact ⟨U,hu,⟨same.plane plane,(checkFaces_iff b).mpr
      (fun f grid sf facet => ok.faces f grid sf (same.symm.facet facet))⟩,
      (cornerScan_iff b).mpr (fun f g v hi grid sf sg vertex =>
        ok.corners f g v hi grid sf sg (same.symm.vertex vertex))⟩

theorem segTest_iff : segTest p q R f = true ↔ Segment p q R f := by
  unfold segTest
  rw [Bool.and_eq_true,Bool.and_eq_true,gridTest_iff,decide_eq_true_eq,both_bits]
  simp only [decide_eq_true_eq]
  exact ⟨fun ⟨⟨grid,t,s,zero,l,r⟩,bounds⟩ => ⟨grid,t,s,zero,l,r,bounds⟩,
    fun h => ⟨⟨h.grid,h.t,h.s,h.zero,h.lo,h.hi⟩,h.bound⟩⟩

theorem Segment.short (h : Segment p q R f) : Short R f :=
  ⟨by have := h.t; omega,h.s⟩

theorem Segment.reverse (h : Segment p q R f) : Segment p q R (backFace f) := by
  refine ⟨h.grid,?_,?_,h.zero,?_,?_,?_⟩
  · simp only [backFace,negative_radius]; exact h.t
  · simp only [backFace,negative_radius]; exact h.s
  · simp only [backFace]; have := h.hi; omega
  · simp only [backFace]; have := h.lo; omega
  · intro hi
    rw [back_slope]
    exact h.bound _

theorem segmentScan_iff :
    segmentScan p q R F S = true ↔
      ∃ f, Segment p q R f ∧ F f = true ∧ F (backFace f) = true ∧ ∀ hi, S f hi = true := by
  simp only [segmentScan,List.any_eq_true,Bool.and_eq_true,segTest_iff,both_bits]
  constructor
  · rintro ⟨c,_,⟨⟨ok,front⟩,back⟩,ends⟩
    exact ⟨_,ok,front,back,ends⟩
  · rintro ⟨f,ok,front,back,ends⟩
    obtain ⟨c,hc,eq⟩ := quad_hit ok.grid ok.short (segSlope_rim ok.zero false)
      (segSlope_rim ok.zero true) (ok.bound false) (ok.bound true)
    exact ⟨c,hc,by rw [eq]; exact ⟨⟨⟨ok,front⟩,back⟩,ends⟩⟩

end Arena.Point
