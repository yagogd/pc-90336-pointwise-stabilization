import Arena.PointStrongPull

/-! No assumption on the full fronts is needed at a positive edge. -/
namespace Arena.Pinned

open Arena.Slope Arena.Point

variable {b c a : Field} {xs : List (Site × Nat)} {H g h f : Signed}
  {p q D J R B : Nat} {X Y z : Site} {i j A k m : Int}

theorem Fixed.across_positive (fixed : Fixed H f m X Y)
    (env : Finite.PinnedEnvelope b (Finite.sources xs) a H)
    (hd : GradientBound b D) (sf : SlopeBound f J) (pre : CornerPremise b f X Y D)
    (cost : Coercive (Cone X Y) f X)
    (inside : Inside H f m X Y i j) (lower : ∃ z, ∀ x, z ≤ H x - f x) :
    ∃ T : Int, ∀ x, T ≤ projection X x → m ≤ H x - f x := by
  have peak := fixed.peak pre.1
  obtain ⟨det,_,c',p',q',ph,h⟩ := pre
  have plain (arc : Arcs (Crest H f m) X Y i j) :
      ∃ T : Int, ∀ x, T ≤ projection X x → m ≤ H x - f x := by
    obtain ⟨R,hR⟩ := arc.protect env (ph.good.plus m) det
      (fun x hx => by unfold Crest; omega) (fun x hx => inside x (by omega))
    exact ⟨(radius X * R : Nat)+1,fun x hx => by
      have := hR _ (far_site X R x (by omega)); omega⟩
  rcases h with polar|⟨u,dx,dy,_,_,_,polar,bx,by',tx,ty⟩
  · exact plain (extend_arcs (origin_arm env peak hd sf ph det polar i)
      (origin_arm env peak.swap hd sf ph (det_swap det) polar.symm j) peak)
  obtain ⟨k,hk,one⟩ := upper_arm env peak hd sf ph det polar bx tx ty i
  rw [cone_swap] at tx ty
  rw [cone_swap] at cost
  have two := upper_positive env peak.swap hd sf ph (det_swap det) polar by' ty cost j
  have arcs := extend_arcs one two peak
  rcases hk with rfl|a
  · exact plain arcs
  · exact protect_wall_high env ph det inside peak a arcs lower

theorem Fixed.vertex_across_positive {u w : Face} {V : List Site} {v : Site} {hi : Bool} {d : Signed}
    (fixed : Fixed H f m (faceAxis w (!hi)) (faceAxis u hi))
    (env : Finite.PinnedEnvelope b (Finite.sources xs) a H)
    (s : Setting b u.p u.q D d) (mem : LinkedList b u.p u.q V)
    (near : NearHull u.p u.q V H B) (vert : Vertex V u w v hi)
    (af : Affine u.p u.q v f) (pre : CornerPremise b f (faceAxis w (!hi)) (faceAxis u hi) D)
    (pos : 0 < u.m) :
    ∃ T : Int, ∀ x, T ≤ projection (faceAxis w (!hi)) x → m ≤ H x - f x := by
  obtain ⟨J,sf⟩ := af.slope_bound s.hp s.hq
  have ng : NearHull w.p w.q V H B := by rw [vert.grid.1,vert.grid.2]; exact near
  have ag : Affine w.p w.q v f := by rw [vert.grid.1,vert.grid.2]; exact af
  obtain ⟨i,hi⟩ := ng.edge ag vert.second vert.rim' m
  obtain ⟨j,hj⟩ := near.edge af vert.first vert.rim m
  obtain ⟨K,hK⟩ := pinned_lower env s.hp s.hq (((mem _).mp vert.mem).accessible s.stable) af
  exact fixed.across_positive env s.grad sf pre (vert.coercive af pos)
    (i:=i) (j:=j) (fun x hx => ⟨hi _ hx,hj _ hx⟩) ⟨_,hK⟩

#print axioms Fixed.vertex_across_positive

end Arena.Pinned
