import Arena.AltTracePhases
import Arena.PinZero

/-! The guards use the very same representative that proves the local
corner premise. If the first axis is simple, the positive projection
of its polar vector rules out a full front. If it is double, the face
test supplies the strict cylinder rate at a zero-cost edge. -/
namespace Arena.Alt.Trace
open Arena.Point Arena.Slope Arena.Pinned

variable {b c a : Field} {xs : List (Site × Nat)} {H h d : Signed}
    {p q D B : Nat} {f g : Face} {X Y v : Site} {V : List Site} {hi : Bool}

theorem rigid_choice (env : Finite.PinnedEnvelope b (Finite.sources xs) a H)
    (u : Setting b f.p f.q D d) (mem : LinkedList b f.p f.q V) (pl : HasPlane V)
    (near : NearHull f.p f.q V H B) (vert : Vertex V f g v hi)
    (af : Affine f.p f.q v h)
    (pre : CornerPremise b h (faceAxis g (!hi)) (faceAxis f hi) D) :
    ∃ m, Fixed H h m (faceAxis g (!hi)) (faceAxis f hi) := by
  obtain ⟨_,lower⟩ := pinned_lower env u.hp u.hq (((mem _).mp vert.mem).accessible u.stable) af
  obtain ⟨_,sf⟩ := af.slope_bound u.hp u.hq
  apply rigid env u.grad sf pre _ ⟨_,lower⟩
    (near.on_cone u.hp u.hq af pl.1 (fun x => (vert.cone x).mp))
  intro m
  have ng : NearHull g.p g.q V H B := by rw [vert.grid.1,vert.grid.2]; exact near
  have ag : Affine g.p g.q v h := by rw [vert.grid.1,vert.grid.2]; exact af
  obtain ⟨i,left⟩ := ng.edge ag vert.second vert.rim' m
  obtain ⟨j,right⟩ := near.edge af vert.first vert.rim m
  exact ⟨i,j,fun x hx => ⟨left _ hx,right _ hx⟩⟩

theorem true_phases (env : Finite.PinnedEnvelope b (Finite.sources xs) a H)
    (u : Setting b p q D d) (mem : LinkedList b p q V) (pl : HasPlane V)
    (near : NearHull p q V H B) : Phases b p q D V H := by
  intro f g v hi grid _ _ vert
  obtain ⟨rfl,rfl⟩ := grid
  have ok := (pairOK_iff u.per g v hi).mp (corner_complete u pl mem vert)
  split at ok
  next hz =>
    subst v
    obtain ⟨h,c,af,phase,polar⟩ := ok
    obtain ⟨w,wx,wy⟩ := axis_dir vert.det
    have rec' := nohalf_recurrent (polar w (Int.le_of_lt wx) (Int.le_of_eq wy.symm) _ wx)
    obtain ⟨m,fix,ext,_⟩ := zero_vertex env u mem near vert af phase rec'
    exact ⟨h,c,m,af,phase,rec',fix,fun _ => ext,fun _ ne => False.elim (ne rfl)⟩
  next ne =>
    obtain ⟨dx,dy,hx,hy,h,c,w,af,phase,dir,ox,oy⟩ := ok
    have pre : CornerPremise b h (faceAxis g (!hi)) (faceAxis f hi) D := by
      refine ⟨vert.det,vert.lower af,c,f.p,f.q,phase,.inr
        ⟨w,dx,dy,dir.ne,dir.nx,dir.ny,dir.polar,ox,oy,
          axisOK_sound D u.per u.stable vert af hx dir.simpleX,?_⟩⟩
      have pb : Axial b g.p g.q := by rw [vert.grid.1,vert.grid.2]; exact u.per
      have ab : Affine g.p g.q v h := by rw [vert.grid.1,vert.grid.2]; exact af
      have other := axisOK_sound D pb u.stable vert.swap ab hy dir.simpleY
      rwa [Bool.not_not,cone_swap] at other
    obtain ⟨m,fix⟩ := rigid_choice env u mem pl near vert af pre
    have rec' := recurrent_of_no_offer phase.per phase.hp phase.hq ox
    refine ⟨h,c,m,af,phase,rec',fix,fun e => False.elim (ne e),?_⟩
    intro hm _
    cases dx
    · exact .inl (dir.polar _ (dir.simpleX rfl))
    rw [axisOK_double] at hx
    rcases Face.doubleTest_sound D u.per hx with pos|⟨_,rates⟩
    · omega
    exact .inr rates

#print axioms true_phases
end Arena.Alt.Trace
