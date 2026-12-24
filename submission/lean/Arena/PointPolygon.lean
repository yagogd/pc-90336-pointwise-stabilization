import Arena.PointVertex
import Arena.PointFaceList
import Arena.PointFan

/-!
A finite family of integer increments containing the origin and spanning
the plane. Only the faces in a computable box are tested. The chosen
phase is allowed to depend on the pair of incident faces.
-/
namespace Arena.Point

open Arena.Slope

def Checked (b : Field) (D : Nat) (f : Face) : Prop :=
  ∃ c : f.Rates b D, ¬ f.ViolationD c

structure PolygonTests (b : Field) (p q : Nat) (V : List Site) (D R : Nat) : Prop where
  faces : ∀ f, OnGrid p q f → Short R f → Facet V f → Checked b D f
  corners : ∀ f g v hi, OnGrid p q f → Short R f → Short R g → Vertex V f g v hi →
    ∃ a, Affine p q v a ∧ CornerPremise b a (faceAxis g (!hi)) (faceAxis f hi) D

variable {b : Field} {V : List Site} {f g : Face} {p q D R : Nat} {hi : Bool}
    {x y u v w t s : Site} {k : Int} {a : Signed}

def Vertex.wing (h : Vertex V f g v hi) (small : radius v ≤ R) (af : Affine f.p f.q v a)
    (pre : CornerPremise b a (faceAxis g (!hi)) (faceAxis f hi) D) :
    Wing b D R f hi where
  other := g
  v := v
  g := a
  X := faceAxis g (!hi)
  Y := faceAxis f hi
  straight := false
  aff := af
  along := h.rim.1
  rate := h.rim.2
  speed := vertex_speed f small
  det := h.det
  tangent := h.tangent
  across := faceAxis_null _ _
  sign := faceAxis_sign _ _
  xp := h.grid.1
  yq := h.grid.2
  along' := h.rim'.1
  second := ⟨h.tangent',faceAxis_null _ _⟩
  lower := pre.2.1
  decay := pre.decline

def FitsWing (V : List Site) (fs : List Face) (w : Wing b D R f hi) : Prop :=
  w.other ∈ fs ∧ ∀ v x, Rim f hi v → MaxAt V v (liftSlope f.p f.q x) → w.zone 0 x

theorem PolygonTests.wing (tests : PolygonTests b p q V D R)
    (plane : HasPlane V) (bound : BoundedList V R)
    (hp : 0 < p) (hq : 0 < q) (mem : f ∈ faceList hp hq V R) (hi : Bool) :
    ∃ w : Wing b D R f hi, FitsWing V (faceList hp hq V R) w := by
  obtain ⟨grid,short,facet⟩ := (faceList_spec hp hq).mp mem
  obtain ⟨v,hv,r⟩ := facet.ends hi
  obtain ⟨g,fg,ng,sg,rev,turn⟩ := facet.neighbor plane hv r
  have ggrid : OnGrid p q g := ⟨ng.1.trans grid.1,ng.2.trans grid.2⟩
  have gshort : Short R g := ⟨fg.t_bound bound,sg⟩
  have vertex : Vertex V f g v hi := ⟨ng,facet,fg,hv,r,rev,turn⟩
  obtain ⟨a,af,pre⟩ := tests.corners f g v hi grid short gshort vertex
  have faa : Affine f.p f.q v a := by rw [grid.1,grid.2]; exact af
  refine ⟨vertex.wing (bound v hv) faa pre,(faceList_spec hp hq).mpr ⟨ggrid,gshort,fg⟩,?_⟩
  intro u x ru max
  have e := r.unique ru
  subst u
  exact (vertex.cone _).mpr max

theorem collect_entries (fs : List Face) (P : Entry b D R → Prop)
    (supply : ∀ f ∈ fs, ∃ e, e.face = f ∧ P e) :
    ∃ L : List (Entry b D R), (∀ e ∈ L, P e) ∧ ∀ f ∈ fs, ∃ e ∈ L, e.face = f := by
  induction fs with
  | nil => exact ⟨[],by simp⟩
  | cons f fs ih =>
    obtain ⟨e,eq,pe⟩ := supply f List.mem_cons_self
    obtain ⟨L,all,hit⟩ := ih (fun x hx => supply _ (List.mem_cons_of_mem f hx))
    refine ⟨e::L,?_,?_⟩
    · intro d hd
      rcases List.mem_cons.mp hd with rfl|a
      · exact pe
      · exact all _ a
    · intro g hg
      rcases List.mem_cons.mp hg with rfl|a
      · exact ⟨_,List.mem_cons_self,eq⟩
      · obtain ⟨d,hd,z⟩ := hit g a
        exact ⟨d,List.mem_cons_of_mem _ hd,z⟩

theorem PolygonTests.covers (tests : PolygonTests b p q V D R)
    (plane : HasPlane V) (bound : BoundedList V R)
    (hp : 0 < p) (hq : 0 < q) (per : Axial b p q) :
    ∃ L : List (Entry b D R), Covers L := by
  let fs := faceList hp hq V R
  let P (e : Entry b D R) := ∀ hi, FitsWing V fs (e.wing hi)
  have supply (f : Face) (hf : f ∈ fs) : ∃ e : Entry b D R, e.face = f ∧ P e := by
    obtain ⟨grid,short,facet⟩ := (faceList_spec hp hq).mp hf
    obtain ⟨c,no⟩ := tests.faces _ grid short facet
    obtain ⟨wing,fit⟩ := Classical.axiomOfChoice (tests.wing plane bound hp hq hf)
    have pb : Axial b f.p f.q := by rw [grid.1,grid.2]; exact per
    exact ⟨⟨f,wing,pb,c,no⟩,rfl,fit⟩
  obtain ⟨L,all,hit⟩ := collect_entries fs P supply
  refine ⟨L,fun e he hi => hit _ (all e he hi).1,?_⟩
  intro x
  obtain ⟨f,v,facet,grid,small,r,mx⟩ := plane.exposed hp hq (liftSlope p q x)
  obtain ⟨e,he,eq⟩ := hit f ((faceList_spec hp hq).mpr
    ⟨grid,⟨facet.t_bound bound,small⟩,facet⟩)
  subst f
  refine ⟨e,he,false,(all e he false).2 v x r ?_⟩
  rw [grid.1,grid.2]
  exact mx

theorem PolygonTests.regular (tests : PolygonTests b p q V D R)
    (plane : HasPlane V) (bound : BoundedList V R)
    (hp : 0 < p) (hq : 0 < q) (per : Axial b p q) :
    ∃ C, RegularGrowth b D R C := by
  obtain ⟨_,cover⟩ := tests.covers plane bound hp hq per
  exact cover.regular

end Arena.Point
