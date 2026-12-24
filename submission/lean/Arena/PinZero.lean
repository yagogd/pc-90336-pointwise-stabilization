import Arena.PinFan

/-! At the origin vertex the full polar cone removes both possible
fronts. The resulting comparison holds outside one ball, including
the far transitions into the adjacent sectors. -/
namespace Arena.Pinned
open Arena.Slope Arena.Point

variable {b c a : Field} {xs : List (Site × Nat)} {H g h : Signed}
  {p q D R B : Nat} {f f' : Face} {X Y x y z u v w : Site} {i j A k m : Int}
  {V : List Site} {d : Signed} {hi : Bool}

theorem extend_exterior (env : Finite.PinnedEnvelope b (Finite.sources xs) a H)
    (phys : Physical b g) (eventual : ∃ T : Nat, ∀ x, T < radius x → g x ≤ H x) (r : Nat) :
    ∃ h, Physical b h ∧ Finite.Capped (Finite.sources xs) a h ∧
      (∀ x, radius x ≤ r → h x = H x) ∧ (∀ x, min (g x) (H x) ≤ h x) := by
  obtain ⟨T,ht⟩ := eventual
  let L := r + T + Finite.sourceRadius xs + 1
  obtain ⟨F,hF,eq⟩ := env.localize L
  let h (x) := if L < radius x then max (F x) (g x) else F x
  have inside (x) (hx : radius x ≤ L) : h x = H x := by simp [h,Nat.not_lt_of_ge hx,eq x hx]
  have pay : Good b h := hF.1.splice (U:=fun x => L < radius x) phys.1
    (by
      intro x y up step min'
      have := radius_adj step.symm
      rw [eq y (by omega)]
      exact ht y (by unfold L at *; omega))
  obtain ⟨A,hA⟩ := hF.2
  obtain ⟨B,hB⟩ := phys.2
  refine ⟨h,⟨pay,max A B,fun x => by have := hA x; have := hB x; unfold h; split <;> omega⟩,
    ?_,fun x hx => inside x (by unfold L; omega),?_⟩
  · intro x hx
    rw [inside x (by have := Finite.sources_bound hx; unfold L; omega)]
    exact env.ceiling x hx
  · intro x
    by_cases small : radius x ≤ L
    · rw [inside x small]; omega
    · unfold h; split <;> omega

theorem zero_protect (env : Finite.PinnedEnvelope b (Finite.sources xs) a H)
    (u : Setting b p q D d) (af : Affine p q O g) (phase : PhaseData b c p q g)
    (det : determinant X Y ≠ 0) (polar : ConePolar c X Y)
    (outside : ∀ m, ∃ i j, Inside H g m X Y i j)
    (upper : ∃ K, ∀ x, Cone X Y 0 x → H x - g x ≤ K) :
    ∃ m, Fixed H g m X Y ∧ (∃ T : Nat, ∀ x, T < radius x → g x + m ≤ H x) ∧
      ∀ r : Nat, ∃ h, Physical b h ∧ Finite.Capped (Finite.sources xs) a h ∧
      (∀ x, radius x ≤ r → h x = H x) ∧ (∀ x, min (g x+m) (H x) ≤ h x) := by
  obtain ⟨C,hC⟩ := pinned_lower env u.hp u.hq (zero_accessible u.stable p q) af
  obtain ⟨B,hB⟩ := upper
  obtain ⟨m,hit,ceil⟩ := deep_max (g:=fun x => H x - g x) (m:=B) det
    (fun x hx => hB x (by unfold depth at hx; unfold Cone; omega)) hC
  have peak : Peak H g m X Y := ⟨hit,ceil⟩
  obtain ⟨i,j,inside⟩ := outside m
  obtain ⟨J,sf⟩ := af.slope_bound u.hp u.hq
  have one := origin_arm env peak u.grad sf phase det polar i
  have two := origin_arm env peak.swap u.grad sf phase (det_swap det) polar.symm j
  have arcs := extend_arcs one two peak
  have ext := arcs.protect env (phase.good.plus m) det
    (fun x hx => by unfold Crest; omega) (fun x hx => inside x (by omega))
  have pg : Physical b g := by
    obtain ⟨L,hL⟩ := finite_label u.hp u.hq g
    refine ⟨phase.good,L,fun x => ?_⟩
    rw [af.expand u.hp u.hq x,dot_symm,dot_zero]
    have := hL x
    omega
  exact ⟨m,protect_plain env phase.good det inside peak arcs,ext,extend_exterior env (pg.plus m) ext⟩

theorem zero_vertex (env : Finite.PinnedEnvelope b (Finite.sources xs) a H)
    (u : Setting b f.p f.q D d) (mem : LinkedList b f.p f.q V)
    (near : NearHull f.p f.q V H B) (vert : Vertex V f f' O hi)
    (af : Affine f.p f.q O g) (phase : PhaseData b c f.p f.q g) (rec' : Recurrent c) :
    ∃ m, Fixed H g m (faceAxis f' (!hi)) (faceAxis f hi) ∧
      (∃ T : Nat, ∀ x, T < radius x → g x + m ≤ H x) ∧
      ∀ r : Nat, ∃ h, Physical b h ∧ Finite.Capped (Finite.sources xs) a h ∧
      (∀ x, radius x ≤ r → h x = H x) ∧ (∀ x, min (g x+m) (H x) ≤ h x) := by
  have weak : WeakCone c (faceAxis f' (!hi)) (faceAxis f hi) := by
    intro x hx hy
    apply flat_polar af phase
    intro w lw
    have := vert.outer x ⟨hx,hy⟩ w ((mem _).mpr lw)
    simpa [liftSlope,dot,O] using this
  apply zero_protect env u af phase vert.det (weak.strong vert.det phase rec') _
    (near.on_cone u.hp u.hq af vert.mem (fun x => (vert.cone x).mp))
  intro m
  have ng : NearHull f'.p f'.q V H B := by rw [vert.grid.1,vert.grid.2]; exact near
  have ag : Affine f'.p f'.q O g := by rw [vert.grid.1,vert.grid.2]; exact af
  obtain ⟨i,hi⟩ := ng.edge ag vert.second vert.rim' m
  obtain ⟨j,hj⟩ := near.edge af vert.first vert.rim m
  exact ⟨i,j,fun x hx => ⟨hi _ hx,hj _ hx⟩⟩

end Arena.Pinned
