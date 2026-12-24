import Arena.AltTraceInterior

/-! A selected plain panel changes the offset by exactly one on
the entire cone of its slope. Other deep sectors are unchanged.
In particular, the zero-slope phase remains an exterior minorant. -/
namespace Arena.Alt.Trace
open Arena.Point Arena.Slope Arena.Pinned

variable {b : Field} {p q D : Nat} {V : List Site} {L : List Panel} {H a : Signed}
    {X Y v : Site} {m : Int}

theorem joined_selected (join : ∀ e ∈ L, Joinable b p q V H e)
    (hp : 0 < p) (hq : 0 < q) (det : determinant X Y ≠ 0)
    (co : ∀ x, Cone X Y 0 x ↔ MaxAt V v (liftSlope p q x))
    (af : Affine p q v a) (fixed : Fixed H a m X Y)
    (sel : ∃ e ∈ L, e.v = v) :
    Fixed (joined H L) a (m+1) X Y ∧ ∀ x, a x + (m+1) ≤ joined H L x := by
  obtain ⟨e,mem,ev⟩ := sel
  have eq := (join _ mem).equal hp hq det co af fixed ev
  have low (x : Site) : a x + (m+1) ≤ joined H L x := by
    have := joined_ge_panel H mem x
    rw [eq x] at this
    omega
  obtain ⟨R,hi⟩ := joined_base join
  obtain ⟨B,hB⟩ := fixed
  refine ⟨⟨B + radius X * R + 1,?_⟩,low⟩
  intro x hx
  have far : R < radius x := by
    apply Nat.lt_of_not_ge
    intro small
    have bd : (projection X x).natAbs ≤ radius X * R := dot_bound X _ small
    unfold Cone at hx
    omega
  have cmp := hi x far
  dsimp only [marked] at cmp
  have := hB x (cone_nested _ _ B _ (by omega) _ hx)
  have := low x
  cases h : base H L x <;> simp only [h,Bool.toNat_false,Bool.toNat_true,
    Int.natCast_zero,Int.natCast_one] at cmp <;> omega

theorem joined_unselected (join : ∀ e ∈ L, Joinable b p q V H e)
    (af : Affine p q v a) (fixed : Fixed H a m X Y)
    (no : ¬∃ e ∈ L, e.v = v) : Fixed (joined H L) a m X Y := by
  let P (e : Panel) (r : Nat) := e ∈ L →
    ∀ x, Cone X Y r x → e.f x + e.m + 1 ≤ a x + m
  have one (e : Panel) : ∃ k, ∀ n ≥ k, P e n := by
    by_cases mem : e ∈ L
    · obtain ⟨k,ok⟩ := (join e mem).strict af fixed (fun eq => no ⟨e,mem,eq⟩)
      exact ⟨k,fun n le _ x hx => ok x (cone_nested _ _ _ _ le _ hx)⟩
    exact ⟨0,fun _ _ h => False.elim (mem h)⟩
  obtain ⟨K,all⟩ := Slope.finite_sync P one L
  obtain ⟨R,hR⟩ := fixed
  refine ⟨K+R,?_⟩
  intro x hx
  have := hR _ (cone_nested _ _ R (K+R) (by omega) _ hx)
  have high : joined H L x ≤ a x + m :=
    joined_le (by omega) (fun e mem => all (K+R) (by omega) e mem mem x hx)
  have := joined_ge H L x
  omega

theorem Phases.joined (ph : Phases b p q D V H)
    (join : ∀ e ∈ L, Joinable b p q V H e) : Phases b p q D V (Trace.joined H L) := by
  intro f g v hi grid sf sg vert
  obtain ⟨a,c,m,af,phase,rec',fix,low,guard⟩ := ph _ _ _ _ grid sf sg vert
  have co (x : Site) := vert.cone x
  simp only [grid.1,grid.2] at co
  by_cases sel : ∃ e ∈ L, e.v = v
  · obtain ⟨raised,le⟩ := joined_selected join phase.hp phase.hq vert.det co af fix sel
    exact ⟨a,c,m+1,af,phase,rec',raised,fun _ => ⟨0,fun x _ => le x⟩,guard⟩
  exact ⟨a,c,m,af,phase,rec',joined_unselected join af fix sel,
    fun eq => (low eq).imp fun x le => Int.le_trans le (joined_ge H L x),guard⟩

#print axioms Phases.joined
end Arena.Alt.Trace
