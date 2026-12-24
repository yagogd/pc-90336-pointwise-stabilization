import Arena.AltTraceCode
import Arena.AltTracePhases
import Arena.FiniteCoverLow

/-! Codes for the actual rays can be fixed before the choice of
activated vertices or the transversal width. -/
namespace Arena.Alt.Trace
open Arena.Point Arena.Slope Arena.Pinned Arena.Finite

inductive Coded (p q : Nat) (V : List Site) : List RayCode → Prop where
  | empty : Coded p q V []
  | one (c : RayCode) (f : Face) (decode : readQuad p q c.1 = f) (side : c.2.1 = true)
      (grid : OnGrid p q f) (small : SmallFace f) (fa : Facet V f)
      (hm : f.m = 0) (lo : f.lo < 0) (up : 0 < f.hi) : Coded p q V [c]
  | pair (c d : RayCode) (f g : Face) (dec : readQuad p q c.1 = f) (ded : readQuad p q d.1 = g)
      (left : c.2.1 = true) (right : d.2.1 = false)
      (grid : OnGrid p q f) (sf : SmallFace f) (sg : SmallFace g)
      (vert : Vertex V f g O false) : Coded p q V [c,d]

variable {b : Field} {p q D A L N : Nat} {xs rs : Rays} {V : List Site}
    {f g : Face} {H h : Signed} {base : Region}

theorem face_code (per : Axial b p q) (grad : GradientBound b D) (gr : OnGrid p q f)
    (fa : Facet V f) (hm : f.m = 0) (hi : Bool) :
    ∃ c : RayCode, readQuad p q c.1 = f ∧ c.2.1 = hi ∧
      rayCheck b p q (lifted p q V) c = true := by
  obtain ⟨x,_,lo⟩ := fa.ends false
  obtain ⟨y,_,up⟩ := fa.ends true
  let c : RayCode := (((f.t,f.s),(x,y)),hi,D)
  have eq : readQuad p q c.1 = f := readQuad_complete gr lo up
  refine ⟨c,eq,rfl,(rayCheck_iff per).mpr ?_⟩
  rw [eq]
  exact ⟨gr,null_t gr fa hm,cyl_gradient grad _⟩

theorem FanRays.codes (fan : FanRays p q V rs) (per : Axial b p q)
    (grad : GradientBound b D) :
    ∃ cs, rays p q cs = rs ∧ checkRays b p q (lifted p q V) cs = true ∧ Coded p q V cs := by
  cases fan with
  | none _ => exact ⟨[],rfl,rfl,.empty⟩
  | edge f gr sm fa hm lo up =>
    obtain ⟨c,dc,side,yes⟩ := face_code per grad gr fa hm true
    exact ⟨[c],by simp [rays,ray,dc,side],by simp [checkRays,yes],
      .one c f dc side gr sm fa hm lo up⟩
  | corner f g gr sf sg vert =>
    have gg : OnGrid p q g := ⟨vert.grid.1.trans gr.1,vert.grid.2.trans gr.2⟩
    obtain ⟨c,dc,l,y⟩ := face_code per grad gr vert.first (vert.rim.1.symm.trans (dot_origin _)) true
    obtain ⟨d,dd,r,z⟩ := face_code per grad gg vert.second (vert.rim'.1.symm.trans (dot_origin _)) false
    exact ⟨[c,d],by simp [rays,ray,dc,dd,l,r],by simp [checkRays,y,z],
      .pair c d f g dc dd l r gr sf sg vert⟩

theorem FanRays.coverLow (fan : FanRays p q V rs) (hp : 0 < p) (hq : 0 < q)
    (pl : HasPlane V) (near : NearHull p q V H L)
    (mem : ∀ f g v hi, OnGrid p q f → SmallFace f → SmallFace g → Vertex V f g v hi →
      (faceAxis g (!hi),faceAxis f hi) ∈ xs) (le : N ≤ A) : CoverLow H xs N rs A := by
  intro M
  obtain ⟨R,out⟩ := fan.low hp hq pl near N M
  refine ⟨R,?_⟩
  intro x big low
  rcases out x big low with ⟨f,g,v,hi,gr,sf,sg,vert,co⟩|⟨r,hr,lane⟩
  · exact .inl ⟨_,mem _ _ _ _ gr sf sg vert,co⟩
  · exact .inr ⟨r,hr,Nat.le_trans lane.1 le,lane.2⟩

theorem restricted_of_cover (cover : CoverLow H xs N rs A) (bd : Upper h)
    (inside : Exterior (fun x => ∀ e ∈ xs, Cone e.1 e.2 N x → h x ≤ marked H base x)) :
    Restricted H base h A rs := by
  obtain ⟨M,above⟩ := bd
  obtain ⟨R,low⟩ := cover M
  obtain ⟨T,ok⟩ := inside
  refine ⟨R+T,?_⟩
  intro x hx gt
  have cmp : H x ≤ M := by have := above x; unfold marked at gt; omega
  rcases low x (by omega) cmp with ⟨e,he,cone⟩|lane
  · exact False.elim (Int.not_le_of_gt gt (ok x (by omega) e he cone))
  exact lane

#print axioms FanRays.codes
#print axioms FanRays.coverLow
end Arena.Alt.Trace
