import Arena.PinPanel
import Arena.AltTraceWidth

/-! Interpretation of the finite tangent certificate. The norm of the
period is determined by the recorded normal, independently of the face
code that happens to witness the strict jump. -/
namespace Arena.Pinned
open Arena.Slope Arena.Point

variable {b : Field} {f : Face} {g a : Signed} {p q D d : Nat} {hi : Bool}
    {X Y v : Site} {V : List Site}

theorem axis_length (f : Face) (hi : Bool) :
    projection (faceAxis f hi) (faceAxis f hi) = projection f.T f.T := by
  cases hi <;>
    simp [faceAxis,liftSlope,orient,times,Slope.normal,projection,Alt.Face.T,lattice,
      Int.mul_neg,Int.mul_comm,Int.add_comm]

theorem JumpProof.sound (h : JumpProof b p q v X Y d)
    (per : Axial b p q) (stable : Stable b) (grad : GradientBound b D)
    (af : Affine p q v g) (zero : Affine p q O a) :
    JumpCaps b g Y X d ∧
      ∃ t, Period b t ∧ Cyl t a ∧ Cyl t g ∧ determinant t X ≠ 0 ∧
        projection X t = 0 ∧ 0 < projection Y t ∧ projection X X = projection t t := by
  obtain ⟨c,hi,n,K,grid,rim,hm,pos,eq,tx,rfl,yes⟩ := h
  let f := readQuad p q c
  have gr : OnGrid p q f := grid
  have ap : Axial b f.p f.q := by rw [gr.1,gr.2]; exact per
  have ag : Affine f.p f.q v g := by rw [gr.1,gr.2]; exact af
  have az : Affine f.p f.q O a := by rw [gr.1,gr.2]; exact zero
  have edge : Point.Rim f hi v := rim
  subst X
  constructor
  · apply edge.jump_caps ag ap stable grad hm pos tx (Alt.Face.jumpTest_sound ap yes)
    intro x
    have e : times n f.S' = lattice f.p f.q (times n f.s) := by
      apply Prod.ext <;> simp only [times,Alt.Face.S',lattice] <;> grind
    change g (shift x (times n f.S')) = _
    rw [e]
    have := ag x (times n f.s)
    rw [dot_times,edge.2] at this
    exact this
  · exact ⟨f.T,ap.period f.t.1 f.t.2,az.cyl (by rw [dot_symm,dot_zero]),
      ag.cyl (edge.1.trans hm),Alt.Trace.tangent_det _ _,faceAxis_null _ _,tx,
      axis_length _ _⟩

theorem jump_proof (fa : Facet V f) (rim : Point.Rim f hi v)
    (per : Axial b f.p f.q) (grad : GradientBound b D) (hm : f.m = 0)
    (pos : if hi then 0 < f.hi else f.lo < 0) (tx : 0 < dot Y f.T)
    (rates : f.Rates b D) (strict : if hi then rates.right < rates.den*f.hi
      else rates.den*f.lo < rates.left) :
    ∃ d, JumpProof b f.p f.q v (faceAxis f hi) Y d := by
  obtain ⟨x,_,lo⟩ := fa.ends false
  obtain ⟨y,_,up⟩ := fa.ends true
  obtain ⟨n,jump⟩ := strict_jump rates hm strict (cyl_gradient grad _)
  let c : Quad := ((f.t,f.s),(x,y))
  have read : readQuad f.p f.q c = f := readQuad_complete ⟨rfl,rfl⟩ lo up
  refine ⟨(projection (faceAxis f hi) (times n f.S')).natAbs,c,hi,n,D,?_⟩
  rw [read]
  exact ⟨⟨rfl,rfl⟩,rim,hm,pos,rfl,tx,rfl,Alt.Face.jumpTest_complete per (cyl_gradient grad _) jump⟩

#print axioms JumpProof.sound
#print axioms jump_proof
end Arena.Pinned
