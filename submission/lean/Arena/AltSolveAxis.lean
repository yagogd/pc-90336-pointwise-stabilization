import Arena.AltSolveTest
import Arena.AltAxis
import Arena.PointOrigin

/-! From the finite vertex checks to the two local descent hypotheses. -/
namespace Arena.Alt
open Arena.Point Arena.Finite Arena.Slope

variable {b : Field} {f g : Face} {D p q R : Nat} {hi d : Bool}
    {V : List Site} {v u : Site} {a : Signed}

theorem axisOK_sound (D : Nat) (per : Axial b f.p f.q) (stable : Stable b)
    (h : Vertex V f g v hi) (af : Affine f.p f.q v a)
    (yes : axisOK b f hi d = true) (simple : d = false → 0 < projection (faceAxis f hi) u) :
    AxisTest b a (Cone (faceAxis g (!hi)) (faceAxis f hi)) (faceAxis g (!hi)) (faceAxis f hi) u D d := by
  cases d
  · obtain ⟨zero,pos⟩ := (axisOK_simple b f hi).mp yes
    exact ⟨simple rfl,h.rim.simple_coercive af zero pos _⟩
  · rw [axisOK_double] at yes
    rcases Face.doubleTest_sound D per yes with pos|⟨zero,c,strict⟩
    · exact Or.inl (h.coercive af pos)
    · exact Or.inr (h.rim.gap af per stable c zero strict h.tangent)

theorem pairOK_sound (D : Nat) (per : Axial b f.p f.q) (stable : Stable b)
    (h : Vertex V f g v hi) (yes : pairOK b f g v hi = true) :
    ∃ a, Affine f.p f.q v a ∧ CornerPremise b a (faceAxis g (!hi)) (faceAxis f hi) D := by
  rw [pairOK_iff per] at yes
  split at yes
  next hz =>
    subst v
    obtain ⟨a,c,af,ph,pol⟩ := yes
    exact ⟨a,af,h.det,h.lower af,c,f.p,f.q,ph,.inl pol⟩
  next =>
    obtain ⟨dx,dy,hx,hy,a,c,u,af,ph,dir,ox,oy⟩ := yes
    refine ⟨a,af,h.det,h.lower af,c,f.p,f.q,ph,.inr
      ⟨u,dx,dy,dir.ne,dir.nx,dir.ny,dir.polar,ox,oy,
        axisOK_sound D per stable h af hx dir.simpleX,?_⟩⟩
    have pb : Axial b g.p g.q := by rw [h.grid.1,h.grid.2]; exact per
    have ab : Affine g.p g.q v a := by rw [h.grid.1,h.grid.2]; exact af
    have other := axisOK_sound D pb stable h.swap ab hy dir.simpleY
    rwa [Bool.not_not,cone_swap] at other

theorem segSlope_strict (s : Segment p q R f) (hn : segSlope f hi ≠ O) :
    if hi then 0 < f.hi else f.lo < 0 := by
  have nz : Point.EndRate f hi ≠ 0 := by
    intro e
    exact hn (by simp [segSlope,e,times,O])
  cases hi
  · change f.lo ≠ 0 at nz
    change f.lo < 0
    have := s.lo
    omega
  · change f.hi ≠ 0 at nz
    change 0 < f.hi
    have := s.hi
    omega

theorem sideOK_sound (per : Axial b f.p f.q) (s : Segment p q R f)
    (yes : sideOK b f hi = true) :
    ∃ a, Affine f.p f.q (segSlope f hi) a ∧ SidePremise b a f.axisZ (faceAxis f hi) := by
  have det := axis_independent f hi (side_axis_pos f)
  rw [sideOK_iff per] at yes
  split at yes
  next hz =>
    obtain ⟨a,c,af,ph,pol⟩ := yes
    rw [hz]
    exact ⟨a,af,det,zero_lower f.hp f.hq af _,c,f.p,f.q,ph,.inl pol⟩
  next hn =>
    obtain ⟨a,c,u,af,ph,pos,pol,ox,oy⟩ := yes
    have rim := segSlope_rim s.zero hi
    have strict := segSlope_strict s hn
    exact ⟨a,af,det,rim.side_lower af s.zero strict,c,f.p,f.q,ph,
      .inr ⟨u,pos,pol,ox,oy,rim.side_coercive af s.zero strict⟩⟩

end Arena.Alt
