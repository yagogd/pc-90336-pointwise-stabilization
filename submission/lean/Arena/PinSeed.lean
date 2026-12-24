import Arena.PinAxisData
import Arena.AltTraceTrue

/-! Common data for a genuine exposed corner. The order can be
reversed to put the paid axis of a tangent wall first. -/
namespace Arena.Pinned
open Arena.Point Arena.Slope

structure Seed (b c : Field) (p q D : Nat) (V : List Site) (H g : Signed)
    (X Y v u : Site) (m i j : Int) : Prop where
  af : Affine p q v g
  ph : PhaseData b c p q g
  rec' : Recurrent c
  pre : CornerPremise b g X Y D
  fixed : Fixed H g m X Y
  cone : ∀ x, Cone X Y 0 x ↔ MaxAt V v (liftSlope p q x)
  pol : Polar c u
  ne : u ≠ O
  nx : 0 ≤ projection X u
  ny : 0 ≤ projection Y u
  inside : Inside H g (m+1) X Y i j
  lower : ∃ z, ∀ x, z ≤ H x - g x

variable {b c a : Field} {xs : List (Site × Nat)} {H g h t : Signed}
  {p q D J d N R B : Nat} {X Y z v u : Site} {i j M L m : Int}
  {V F : List Site} {f f' : Face} {dx dy hi : Bool}

theorem Seed.swap (s : Seed b c p q D V H g X Y v u m i j) :
    Seed b c p q D V H g Y X v u m j i :=
  ⟨s.af,s.ph,s.rec',premise_swap s.pre,s.fixed.swap,by rw [cone_swap]; exact s.cone,
    s.pol,s.ne,s.ny,s.nx,s.inside.swap,s.lower⟩

theorem Seed.plain (s : Seed b c p q D V H g X Y v u m i j)
    (env : Finite.PinnedEnvelope b (Finite.sources xs) a H)
    (hd : GradientBound b D) (sh : Finite.Shape F (p*q) H)
    (x : Way c p q g X Y B) (y : Way c p q g Y X J)
    (floor : ∃ T : Nat, ∀ z, T < radius z → g z + m ≤ H z) :
    ∃ e, Genuine b p q xs V H e ∧ e.v = v := by
  let e : Panel := ⟨X,Y,v,g,m,i,j,false⟩
  have check := prepare_plain (e:=e) env hd sh s.pre.1 s.af s.ph s.rec' s.fixed
    s.inside rfl x y floor
  exact ⟨e,⟨check,s.cone,c,u,s.ph,s.pol,s.ne,s.nx,s.ny⟩,rfl⟩

theorem Seed.wall (s : Seed b c p q D V H g X Y v u m i j)
    (env : Finite.PinnedEnvelope b (Finite.sources xs) a H)
    (hd : GradientBound b D) (sh : Finite.Shape F (p*q) H)
    (x : ¬ReverseOffer c p q X Y dx) (y : ¬ReverseOffer c p q Y X dy)
    (no : dy = false → ¬FullFront c X)
    (cost : Coercive (Cone X Y) g X) (jump : JumpProof b p q v X Y d) :
    ∃ e, Genuine b p q xs V H e ∧ e.v = v := by
  obtain ⟨_,sf⟩ := s.af.slope_bound s.ph.hp s.ph.hq
  have high := s.fixed.across_positive env hd sf s.pre cost
    (i:=i) (j:=j) (fun z hz => s.inside z (by omega)) s.lower
  let e : Panel := ⟨X,Y,v,g,m,i,j,true⟩
  have check := prepare_wall (e:=e) env hd sh s.pre.1 s.af s.ph s.rec' s.fixed
    s.inside rfl x y no cost jump high
  exact ⟨e,⟨check,s.cone,c,u,s.ph,s.pol,s.ne,s.nx,s.ny⟩,rfl⟩

theorem Seed.choose (s : Seed b c p q D V H g X Y v u m i j)
    (env : Finite.PinnedEnvelope b (Finite.sources xs) a H)
    (hd : GradientBound b D) (sh : Finite.Shape F (p*q) H)
    (x : ¬ReverseOffer c p q X Y dx) (y : ¬ReverseOffer c p q Y X dy)
    (dir : TestDir c X Y dx dy u)
    (left : AxisData b c p q v g X Y dx) (right : AxisData b c p q v g Y X dy) :
    ∃ e, Genuine b p q xs V H e ∧ e.v = v := by
  rcases left with a|⟨cost,d,jump⟩
  · rcases right with a'|⟨cost,d,jump⟩
    · obtain ⟨_,sf⟩ := s.af.slope_bound s.ph.hp s.ph.hq
      have floor := boundary_both s.fixed env hd sf s.pre s.ph a a'
        (i:=i) (j:=j) (fun z hz => s.inside z (by omega)) s.lower
      exact s.plain env hd sh (a.way a' x) (a'.way a y) floor
    · rw [cone_swap] at cost
      exact s.wall env hd sh x y (fun e => dir.polar _ (dir.simpleY e)) cost jump
  · rw [cone_swap] at cost
    exact s.swap.wall env hd sh y x (fun e => dir.polar _ (dir.simpleX e)) cost jump

theorem seed_vertex (env : Finite.PinnedEnvelope b (Finite.sources xs) a H)
    (s : Setting b f.p f.q D t) (mem : LinkedList b f.p f.q V)
    (near : NearHull f.p f.q V H B) (vert : Vertex V f f' v hi)
    (af : Affine f.p f.q v g) (ph : PhaseData b c f.p f.q g) (rec' : Recurrent c)
    (pre : CornerPremise b g (faceAxis f' (!hi)) (faceAxis f hi) D)
    (fix : Fixed H g m (faceAxis f' (!hi)) (faceAxis f hi))
    (pol : Polar c u) (ne : u ≠ O)
    (nx : 0 ≤ projection (faceAxis f' (!hi)) u) (ny : 0 ≤ projection (faceAxis f hi) u) :
    ∃ i j, Seed b c f.p f.q D V H g (faceAxis f' (!hi)) (faceAxis f hi) v u m i j := by
  have ag : Affine f'.p f'.q v g := by rw [vert.grid.1,vert.grid.2]; exact af
  have ng : NearHull f'.p f'.q V H B := by rw [vert.grid.1,vert.grid.2]; exact near
  obtain ⟨i,left⟩ := ng.edge ag vert.second vert.rim' (m+1)
  obtain ⟨j,right⟩ := near.edge af vert.first vert.rim (m+1)
  obtain ⟨_,low⟩ := pinned_lower env s.hp s.hq (((mem _).mp vert.mem).accessible s.stable) af
  exact ⟨i,j,af,ph,rec',pre,fix,vert.cone,pol,ne,nx,ny,
    fun z hz => ⟨left z hz,right z hz⟩,_,low⟩

#print axioms Seed.choose
end Arena.Pinned
