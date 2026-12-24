import Arena.PointRedirect

/-!
Extremal relative contacts of two affine recurrent phases. Distinct
normalized phases force the same unoriented line for every polar vector.
-/
namespace Arena.Point

open Arena.Slope

variable {b c d : Field} {f g : Signed} {p q : Nat} {n m x y z u X Y v w : Site}

theorem PhaseData.good (phase : PhaseData b c p q f) : Good b f := by
  apply good_res_iff.mpr
  intro x
  rw [phase.residual]
  have := phase.stable x
  omega

theorem PhaseData.same (phase : PhaseData b c p q f) (other : PhaseData b d p q g)
    (e : gauge f = gauge g) : c = d := by
  funext x
  have cmp := gauge_difference e
  have := cmp x
  have := cmp (E x)
  have := cmp (W x)
  have := cmp (N x)
  have := cmp (S x)
  have hc := phase.residual x
  have hd := other.residual x
  unfold res at hc hd
  omega

theorem PhaseData.relative (phase : PhaseData b c p q f)
    (af : Affine p q v f) (ag : Affine p q v g) (good : Good b g) :
    ∃ P : Site → Prop, (∃ x, P x) ∧ Periodic P p q ∧ Supported c P ∧
      ∀ x, P x → ∀ y, g y-f y ≤ g x-f x := by
  obtain ⟨B,hB⟩ := finite_label phase.hp phase.hq (fun r => g r - f r)
  have up (x : Site) (_ : True) : g x - f x ≤ B := by
    rw [ag.expand phase.hp phase.hq x,af.expand phase.hp phase.hq x]
    have := hB x
    omega
  obtain ⟨z,_,hz⟩ := intMax (fun _ => True) (fun x => g x - f x) O trivial B up
  let Z : Zones := fun _ _ => True
  have top : Ceiling Z f g 0 (g z - f z) := hz
  let P := Contact Z f g 0 (g z - f z)
  refine ⟨P,⟨z,trivial,rfl⟩,?_,quota_supported (fun _ hx =>
    phase.contact good top hx (fun _ _ => trivial)),?_⟩
  · intro x i
    simp only [P,Contact,Z,af x i,ag x i,Int.add_sub_add_right]
  · intro x hx y
    rw [hx.2]
    exact hz y trivial

theorem PhaseData.parallel (phase : PhaseData b c p q f) (other : PhaseData b d p q g)
    (af : Affine p q v f) (ag : Affine p q v g)
    (hc : Recurrent c) (hd : Recurrent d) (ne : gauge f ≠ gauge g) :
    ∃ m, m ≠ O ∧ (∀ u, Polar c u → projection m u = 0) ∧
      (∀ w, Polar d w → projection m w = 0) := by
  obtain ⟨P,pne,perP,hp,high⟩ := phase.relative af ag other.good
  obtain ⟨Q,qne,perQ,hq,low⟩ := other.relative ag af phase.good
  have apart (x : Site) (a : P x) (t : Q x) : False := by
    apply ne
    funext y
    unfold gauge
    have := high x a y
    have := low x t y
    have := high x a O
    have := low x t O
    omega
  obtain ⟨m,nm,mp,mq⟩ := parallel_walls phase.hp phase.hq perP perQ apart
    (hp.winds pne hc phase.hp phase.hq) (hq.winds qne hd phase.hp phase.hq)
  exact ⟨m,nm,fun _ pol => pol.orthogonal phase.stable hp nm mp,
    fun _ pol => pol.orthogonal other.stable hq nm mq⟩

end Arena.Point
