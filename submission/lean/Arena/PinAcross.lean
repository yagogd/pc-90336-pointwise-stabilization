import Arena.PinZero

/-! A one-sided comparison up to and across a transition. The transverse
face must have no inward full front. The opposite one may have one. -/

namespace Arena.Pinned
open Arena.Slope Arena.Point

variable {b c a : Field} {xs : List (Site × Nat)} {H g h f : Signed}
  {p q D J R B : Nat} {X Y z : Site} {i j A k m : Int}

theorem Fixed.peak (fixed : Fixed H f m X Y) (det : determinant X Y ≠ 0) :
    Peak H f m X Y := by
  obtain ⟨R,hR⟩ := fixed
  constructor
  · intro T
    obtain ⟨z,hz⟩ := depth_exists det (max R T)
    exact ⟨z,hR _ (by unfold depth at hz; unfold Cone; omega),by omega⟩
  · exact ⟨R,fun x hx => Int.le_of_eq (hR _ (by unfold depth at hx; unfold Cone; omega))⟩

theorem Fixed.across (fixed : Fixed H f m X Y)
    (env : Finite.PinnedEnvelope b (Finite.sources xs) a H)
    (hd : GradientBound b D) (sf : SlopeBound f J) (pre : CornerPremise b f X Y D)
    (phase : PhaseData b c p q f) (no : ¬FullFront c Y)
    (inside : Inside H f m X Y i j) (lower : ∃ z, ∀ x, z ≤ H x - f x) :
    ∃ T : Int, ∀ x, T ≤ projection X x → m ≤ H x - f x := by
  have peak := fixed.peak pre.1
  obtain ⟨det,_,c',p',q',ph,h⟩ := pre
  have eq : c' = c := by
    funext x
    have := ph.residual x
    have := phase.residual x
    omega
  subst c'
  have plain (arc : Arcs (Crest H f m) X Y i j) :
      ∃ T : Int, ∀ x, T ≤ projection X x → m ≤ H x - f x := by
    obtain ⟨R,hR⟩ := arc.protect env (phase.good.plus m) det
      (fun x hx => by unfold Crest; omega) (fun x hx => inside x (by omega))
    exact ⟨(radius X * R : Nat)+1,fun x hx => by
      have := hR _ (far_site X R x (by omega)); omega⟩
  rcases h with polar|⟨u,dx,dy,_,_,_,polar,bx,by',tx,ty⟩
  · exact plain (extend_arcs (origin_arm env peak hd sf ph det polar i)
      (origin_arm env peak.swap hd sf ph (det_swap det) polar.symm j) peak)
  obtain ⟨k,hk,one⟩ := upper_arm env peak hd sf ph det polar bx tx ty i
  rw [cone_swap] at tx ty
  obtain ⟨t,ht,two⟩ := upper_arm env peak.swap hd sf ph (det_swap det) polar by' ty tx j
  have := ht.resolve_right no
  subst t
  have arcs := extend_arcs one two peak
  rcases hk with rfl|a
  · exact plain arcs
  · exact protect_wall_high env phase det inside peak a arcs lower

theorem Fixed.vertex_across {u w : Face} {V : List Site} {v : Site} {hi : Bool} {d : Signed}
    (fixed : Fixed H f m (faceAxis w (!hi)) (faceAxis u hi))
    (env : Finite.PinnedEnvelope b (Finite.sources xs) a H)
    (s : Setting b u.p u.q D d) (mem : LinkedList b u.p u.q V)
    (near : NearHull u.p u.q V H B) (vert : Vertex V u w v hi)
    (af : Affine u.p u.q v f) (pre : CornerPremise b f (faceAxis w (!hi)) (faceAxis u hi) D)
    (phase : PhaseData b c p q f) (no : ¬FullFront c (faceAxis u hi)) :
    ∃ T : Int, ∀ x, T ≤ projection (faceAxis w (!hi)) x → m ≤ H x - f x := by
  obtain ⟨J,sf⟩ := af.slope_bound s.hp s.hq
  have ng : NearHull w.p w.q V H B := by rw [vert.grid.1,vert.grid.2]; exact near
  have ag : Affine w.p w.q v f := by rw [vert.grid.1,vert.grid.2]; exact af
  obtain ⟨i,hi⟩ := ng.edge ag vert.second vert.rim' m
  obtain ⟨j,hj⟩ := near.edge af vert.first vert.rim m
  obtain ⟨K,hK⟩ := pinned_lower env s.hp s.hq (((mem _).mp vert.mem).accessible s.stable) af
  exact fixed.across env s.grad sf pre phase no
    (i:=i) (j:=j) (fun x hx => ⟨hi _ hx,hj _ hx⟩) ⟨_,hK⟩

#print axioms Fixed.vertex_across

end Arena.Pinned
