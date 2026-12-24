import Arena.AltTraceDirections

/-! The guard and the rear bound needed to glue a genuine ray are
consequences of the vertex data of the base and of its growth bounds.
Nothing is assumed about the proposed bit mask in these lemmas. -/
namespace Arena.Alt.Trace
open Arena.Point Arena.Slope Arena.Pinned

def Phases (b : Field) (p q D : Nat) (V : List Site) (F : Signed) : Prop :=
  ∀ f g v hi, OnGrid p q f → SmallFace f → SmallFace g → Vertex V f g v hi →
    ∃ a c m, Affine p q v a ∧ PhaseData b c p q a ∧ Recurrent c ∧
      Fixed F a m (faceAxis g (!hi)) (faceAxis f hi) ∧
      (v = O → Exterior (fun x => a x + m ≤ F x)) ∧
      (f.m = 0 → v ≠ O → (¬ FullFront c (faceAxis f hi)) ∨
        ∃ rates : f.Rates b D, if hi then rates.right < rates.den*f.hi
          else rates.den*f.lo < rates.left)

variable {b : Field} {F : Signed} {V : List Site} {p q D B : Nat} {f g : Face}
    {v : Site} {hi : Bool}

theorem Phases.positive (ph : Phases b p q D V F) (pl : HasPlane V)
    (near : NearHull p q V F B) (grad : GradientBound b D) (gr : OnGrid p q f)
    (sm : SmallFace f) (fa : Facet V f) (hm : f.m = 0)
    (pos : if hi then 0 < f.hi else f.lo < 0) : Positive b F f.T (faceAxis f hi) := by
  obtain ⟨v,hv,r⟩ := fa.ends hi
  obtain ⟨g,fg,grid,tg,rg,angle⟩ := fa.neighbor pl hv r
  have vert : Vertex V f g v hi := ⟨grid,fa,fg,hv,r,rg,angle⟩
  have ne : v ≠ O := by
    intro eq
    have := r.2
    rw [eq,dot_origin] at this
    cases hi <;> simp [Point.EndRate] at pos this <;> omega
  obtain ⟨a,c,m,aff,phase,rec',fix,_,guard⟩ := ph _ _ _ _ gr sm tg vert
  rw [← gr.1,← gr.2] at aff phase
  have cy : Cyl f.T a := aff.cyl (r.1.trans hm)
  refine ⟨high_t near gr hv r hm pos,_,Carries.fixed fix cy (faceAxis_null f hi) vert.tangent,?_⟩
  rcases guard hm ne with no|⟨rates,strict⟩
  · exact ⟨_,fun w => (attained_guard r hm pos aff phase rec' no w).plus m⟩
  obtain ⟨w,ok⟩ := strict_guard r hm pos aff grad rates strict
  exact ⟨w,fun i => (ok i).plus m⟩

theorem Phases.base (ph : Phases b p q D V F) (gr : OnGrid p q f)
    (sm : SmallFace f) (sg : SmallFace g) (vert : Vertex V f g O hi) :
    Base b F f.T (faceAxis f hi) := by
  obtain ⟨a,c,m,aff,phase,_,fix,low,_⟩ := ph _ _ _ _ gr sm sg vert
  obtain ⟨L,bd⟩ := bounded_zero phase aff
  have phys : Physical b a := ⟨phase.good,L,fun x => by have := bd x; omega⟩
  rw [← gr.1,← gr.2] at aff
  have cy : Cyl f.T a := aff.cyl (dot_origin f.t)
  exact ⟨_,phys.plus m,cy.plus m,low rfl,Carries.fixed fix cy (faceAxis_null f hi) vert.tangent⟩

theorem Phases.edge (ph : Phases b p q D V F) (per : Axial b p q) (pl : HasPlane V)
    (near : NearHull p q V F B) (grad : GradientBound b D) (gr : OnGrid p q f)
    (sm : SmallFace f) (fa : Facet V f) (hm : f.m = 0) (lo : f.lo < 0) (up : 0 < f.hi) :
    Ready b (lifted p q V) F f true := by
  refine ⟨by rw [gr.1,gr.2]; exact per,null_t gr fa hm,rear_t pl near gr fa hm _,
    ph.positive pl near grad gr sm fa hm up,.inl ?_⟩
  rw [← axis_flip]
  exact ph.positive pl near grad gr sm fa hm lo

theorem Phases.flank (ph : Phases b p q D V F) (per : Axial b p q) (pl : HasPlane V)
    (near : NearHull p q V F B) (grad : GradientBound b D) (gr : OnGrid p q f)
    (sm : SmallFace f) (sg : SmallFace g) (vert : Vertex V f g O hi) :
    Ready b (lifted p q V) F f (!hi) := by
  have hm := vert.rim.1.symm.trans (dot_origin _)
  have pos : if !hi then 0 < f.hi else f.lo < 0 := by
    have := vert.rim.2
    rw [dot_origin] at this
    have := f.proper
    cases hi <;> simp [Point.EndRate] at * <;> omega
  refine ⟨by rw [gr.1,gr.2]; exact per,null_t gr vert.first hm,
    rear_t pl near gr vert.first hm _,ph.positive pl near grad gr sm vert.first hm pos,.inr ?_⟩
  rw [← axis_flip,Bool.not_not]
  exact ph.base gr sm sg vert

theorem Phases.corner (ph : Phases b p q D V F) (per : Axial b p q) (pl : HasPlane V)
    (near : NearHull p q V F B) (grad : GradientBound b D) (gr : OnGrid p q f)
    (sm : SmallFace f) (sg : SmallFace g) (vert : Vertex V f g O false) :
    Ready b (lifted p q V) F f true ∧ Ready b (lifted p q V) F g false :=
  ⟨ph.flank per pl near grad gr sm sg vert,
    ph.flank per pl near grad ⟨vert.grid.1.trans gr.1,vert.grid.2.trans gr.2⟩ sg sm vert.swap⟩

#print axioms Phases.edge
#print axioms Phases.corner
end Arena.Alt.Trace
