import Arena.AltTraceAligned
import Arena.PinTrue

/-! The exact panel for a vertex may have its two axes interchanged
or represented with different scales. Equality of the zero-depth
cones suffices for both finite coverage tests. -/
namespace Arena.Alt.Trace
open Arena.Point Arena.Slope Arena.Pinned Arena.Finite

def AllVertices (p q : Nat) (V : List Site) (L : List Panel) :=
  ∀ f g v hi, OnGrid p q f → SmallFace f → SmallFace g → Vertex V f g v hi →
    ∃ e ∈ L, e.v = v

variable {b : Field} {xs : List (Site × Nat)} {H : Signed} {L : List Panel}
    {p q P Q D K N R k : Nat} {V ns ms : List Site} {rs : Rays}

theorem AllVertices.initial (all : AllVertices p q V L) (hp : 0 < p) (hq : 0 < q)
    (pl : HasPlane V) (gen : ∀ e ∈ L, Genuine b p q xs V H e) (x : Site) :
    ∃ e ∈ L, Cone e.X e.Y 0 x := by
  obtain ⟨f,v,fa,grid,sm,r,mx⟩ := pl.exposed hp hq (liftSlope p q x)
  obtain ⟨g,fg,gr,sg,r',angle⟩ := fa.neighbor pl mx.1 r
  have vert : Vertex V f g v false := ⟨gr,fa,fg,mx.1,r,r',angle⟩
  obtain ⟨e,he,eq⟩ := all _ _ _ _ grid sm sg vert
  exact ⟨e,he,((gen _ he).cone x).mpr (by rw [eq]; exact mx)⟩

theorem AllVertices.coverAll (all : AllVertices p q V L) (hp : 0 < p) (hq : 0 < q)
    (pl : HasPlane V) (gen : ∀ e ∈ L, Genuine b p q xs V H e)
    (mem : ∀ e ∈ L, e.X ∈ ms ∧ e.Y ∈ ms) (le : N ≤ R) :
    CoverAll (L.map Panel.pair) N ms R := by
  intro x
  obtain ⟨e,he,hx⟩ := all.initial hp hq pl gen x
  obtain ⟨_,check⟩ := (gen _ he).check
  have det := check.1
  unfold Cone at hx
  by_cases lo : projection e.X x < N
  · exact .inr (.inr ⟨e.X,(mem _ he).1,det_nz det,by omega⟩)
  by_cases hi : projection e.Y x < N
  · exact .inr (.inr ⟨e.Y,(mem _ he).2,det_nz (det_swap det),by omega⟩)
  exact .inl ⟨e.pair,List.mem_map.mpr ⟨e,he,rfl⟩,by
    change Cone e.X e.Y N x
    unfold Cone; omega⟩

theorem AllVertices.depth (all : AllVertices p q V L) (hp : 0 < p) (hq : 0 < q)
    (gen : ∀ e ∈ L, Genuine b p q xs V H e) (N : Nat) :
    ∃ A : Nat, ∀ x, NearVertex p q V A x → ∃ e ∈ L, Cone e.X e.Y N x := by
  obtain ⟨cs,ok⟩ := corner_exists hp hq V
  let P (c : Face × Face × Site × Bool) (A : Nat) := c ∈ cs →
    ∀ x, Cone (faceAxis c.2.1 (!c.2.2.2)) (faceAxis c.1 c.2.2.2) A x →
      ∃ e ∈ L, Cone e.X e.Y N x
  have one (c : Face × Face × Site × Bool) : ∃ T : Nat, ∀ A ≥ T, P c A := by
    by_cases mc : c ∈ cs
    · obtain ⟨f,g,v,hi⟩ := c
      obtain ⟨grid,sf,sg,vert⟩ := (ok _ _ _ _).mp mc
      obtain ⟨e,he,eq⟩ := all _ _ _ _ grid sf sg vert
      obtain ⟨_,check⟩ := (gen _ he).check
      have sub (x : Site) (hx : Cone (faceAxis g (!hi)) (faceAxis f hi) 0 x) :
          Cone e.X e.Y 0 x := by
        apply ((gen _ he).cone x).mpr
        have := (vert.cone x).mp hx
        rw [grid.1,grid.2] at this
        rw [eq]; exact this
      obtain ⟨T,ht⟩ := deep_subset check.1 sub N
      exact ⟨T,fun A le _ x hx => ⟨e,he,ht x (cone_nested _ _ T A le x hx)⟩⟩
    exact ⟨0,fun _ _ h => False.elim (mc h)⟩
  obtain ⟨T,ht⟩ := Slope.finite_sync P one cs
  refine ⟨T,?_⟩
  rintro x ⟨f,g,v,hi,grid,sf,sg,vert,hx⟩
  have m := (ok _ _ _ _).mpr ⟨grid,sf,sg,vert⟩
  exact ht _ (Nat.le_refl T) _ m m x hx

theorem AllVertices.coverLow (all : AllVertices p q V L) (hp : 0 < p) (hq : 0 < q)
    (pl : HasPlane V) (gen : ∀ e ∈ L, Genuine b p q xs V H e)
    (near : NearHull p q V H K) (fan : FanRays p q V rs) (N : Nat) :
    ∃ A : Nat, ∀ B ≥ A, CoverLow H (L.map Panel.pair) N rs B := by
  obtain ⟨A,ok⟩ := all.depth hp hq gen N
  refine ⟨A,?_⟩
  intro B size M
  obtain ⟨T,ht⟩ := fan.low hp hq pl near A M
  refine ⟨T,?_⟩
  intro x far small
  rcases ht x far small with h|⟨r,m,lane⟩
  · obtain ⟨e,he,co⟩ := ok x h
    exact .inl ⟨e.pair,List.mem_map.mpr ⟨e,he,rfl⟩,co⟩
  exact .inr ⟨r,m,Nat.le_trans lane.1 size,lane.2⟩

#print axioms AllVertices.coverLow
#print axioms AllVertices.coverAll
end Arena.Alt.Trace
