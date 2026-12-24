import Arena.AltTraceGate
import Arena.FinitePolygon
import Arena.FinitePinsOracle

/-! Obtain common finite data for the true envelope from a list of genuine
panels. After the list of rays has been chosen, any sufficiently large
exterior radius is allowed. -/
namespace Arena.Alt.Trace
open Arena.Point Arena.Slope Arena.Pinned Arena.Finite

variable {b a : Field} {xs : List (Site × Nat)} {H d : Signed} {L : List Panel}
    {p q J K : Nat} {V : List Site}

theorem checks_later (gen : ∀ e ∈ L, Genuine b p q xs V H e) :
    ∃ N, ∀ e ∈ L, PanelCheck b p q xs H N e := by
  let P (e : Panel) (N : Nat) := e ∈ L → PanelCheck b p q xs H N e
  have one (e : Panel) : ∃ M : Nat, ∀ N ≥ M, P e N := by
    by_cases h : e ∈ L
    · obtain ⟨M,ok⟩ := (gen e h).check
      exact ⟨M,fun _ le _ => ok.later le⟩
    exact ⟨0,fun _ _ h' => False.elim (h h')⟩
  obtain ⟨N,ok⟩ := Slope.finite_sync P one L
  exact ⟨N,fun e m => ok N (Nat.le_refl _) e m m⟩

theorem true_setup (env : Finite.PinnedEnvelope b (Finite.sources xs) a H)
    (u : Setting b p q J d) (mem : LinkedList b p q V) (pl : HasPlane V)
    (near : NearHull p q V H K) (sh : Shape (lifted p q V) (p*q) H)
    (no : ¬ PinPossible b xs a) (gen : ∀ e ∈ L, Genuine b p q xs V H e)
    (all : AllVertices p q V L) :
    ∃ N cs A ns P Q D ms R, Coded p q V cs ∧ Gate b p q cs L ∧
      ∀ r ≥ R, Setup b p q xs a (lifted p q V) (p*q) H N cs A ns P Q D L ms r := by
  obtain ⟨N,checks⟩ := checks_later gen
  obtain ⟨ns,P,Q,D,aligned⟩ :=
    aligned_exists u.hp u.hq sh (L:=L) (fun e he => (checks e he).2.1) N
  obtain ⟨rs,fan⟩ := fan_exists pl p q
  obtain ⟨cs,eq,yes,code⟩ := fan.codes u.per u.grad
  obtain ⟨A,low⟩ := all.coverLow u.hp u.hq pl gen near fan N
  let ms := ns ++ (rays p q cs).map Prod.snd
  let R := N+A+D+sourceRadius xs
  have axes (e : Panel) (m : e ∈ L) : e.X ∈ ms ∧ e.Y ∈ ms := by
    have d := aligned.2.2.2.2 e m
    exact ⟨List.mem_append_left _ d.1,List.mem_append_left _ d.2.1⟩
  have a0 : Affine p q O (fun _ => 0) := by intro x j; simp [dot,O]
  have adm := checkRays_sound u.per a0 yes
  have nonneg : ∀ x, 0 ≤ H x :=
    env.major _ (Physical.zero u.stable) (fun _ _ => by exact Int.natCast_nonneg _)
  refine ⟨N,cs,A,ns,P,Q,D,ms,R,code,gate_cases u.hp u.hq u.per mem gen yes,?_⟩
  intro r size
  have hN : N ≤ r := by unfold R at size; omega
  refine ⟨nonneg,env.localize.good,env.ceiling,(fun ok => no (env.possible_iff.mpr ok)),
    checks,aligned,yes,?_,all.coverAll u.hp u.hq pl gen axes hN,hN,by unfold R at size; omega,
    ?_,?_,?_⟩
  · rw [eq]
    exact low A (Nat.le_refl _)
  · intro e he
    have d := aligned.2.2.2.2 e he
    exact ⟨(axes e he).1,(axes e he).2,by have := d.2.2.1; unfold R at size; omega,
      by have := d.2.2.2.1; unfold R at size; omega⟩
  · intro s hs
    exact ⟨List.mem_append_right _ (List.mem_map.mpr ⟨s,hs,rfl⟩),
      det_nz (det_swap (adm s hs).2.2.1)⟩
  · intro x hx
    have := sources_bound hx
    unfold R at size
    omega

#print axioms true_setup
end Arena.Alt.Trace
