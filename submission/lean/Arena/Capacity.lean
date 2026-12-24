import Arena.Transfer
namespace Arena

def Survives (b : Field) (s : Site) (m : Nat) : Prop := ∃ v, Stabilizer (add b s m) v
def DropBound (b : Field) (s : Site) (D : Nat) : Prop :=
  ∀ v, Stabilizer b v → ∀ y, Adj s y → v s ≤ v y + D
def GradientBound (b : Field) (D : Nat) : Prop := ∀ s, DropBound b s D

theorem stab_mono {b c v : Field} (h : ∀ x, b x ≤ c x) (g : Stabilizer c v) :
    Stabilizer b v := by
  intro x
  have := h x
  have := g x
  omega

theorem stable_zero {b : Field} (hb : Stable b) : Stabilizer b (fun _ => 0) := by
  intro x
  simpa [incoming] using hb x

theorem stab_truncate {b u : Field} (hu : Stabilizer b u) (n : Nat)
    (ok : ∀ x, n < u x → b x ≤ 3) : Stabilizer b (fun x => min (u x) n) := by
  intro x
  by_cases h : u x ≤ n
  · have hh := incoming_mono (u:=fun y => min (u y) n) (v:=u) (fun y => Nat.min_le_left _ _) x
    have := hu x
    simp only [Nat.min_eq_left h]
    omega
  · have hb := ok x (by omega)
    simp only [incoming]
    omega

theorem stab_add_truncate {b u : Field} {s : Site} {m : Nat} (hb : Stable b)
    (hu : Stabilizer (add b s m) u) : Stabilizer (add b s m) (fun x => min (u x) (u s)) := by
  apply stab_truncate hu
  intro x hx
  have ne : x ≠ s := by intro h; subst x; omega
  simpa [add, ne] using hb x

theorem bounded_of_point {b : Field} {s : Site} {m : Nat} (hb : Stable b)
    (h : ¬ Explodes (add b s m)) :
    ∃ B, ∀ x t, count (add b s m) t x ≤ B := by
  obtain ⟨v,hv⟩ := no_explosion_iff.mp h
  exact ⟨v s,fun x t => Nat.le_trans (least_action (stab_add_truncate hb hv) t x)
    (Nat.min_le_right _ _)⟩

theorem survive_of_drop {b v : Field} {s y : Site} {m : Nat} (hb : Stable b)
    (hv : Stabilizer b v) (e : Adj s y) (gap : v y + m ≤ v s) : Survives b s m := by
  let w : Field := fun x => min (v x) (v s)
  have hw : Stabilizer b w := stab_truncate hv (v s) (fun x _ => hb x)
  refine ⟨w, ?_⟩
  intro x
  by_cases h : x = s
  · subst x
    have := hb s
    simp only [add, ↓reduceIte, incoming, w]
    rcases e with rfl | rfl | rfl | rfl <;> omega
  · simpa [add,h] using hw x

theorem drop_of_explosion {b : Field} {s : Site} {m : Nat} (hb : Stable b)
    (he : Explodes (add b s m)) : DropBound b s (m-1) := by
  intro v hv y e
  have hn := explodes_iff.mp he
  have h : ¬ v y + m ≤ v s := fun g => hn (survive_of_drop hb hv e g)
  omega

theorem explosion_of_drop {b : Field} {s : Site} {D m : Nat} (h : DropBound b s D)
    (big : 4*D+3 < b s+m) : Explodes (add b s m) := by
  apply explodes_iff.mpr
  rintro ⟨v,hv⟩
  have hw := stab_mono (b:=b) (c:=add b s m) (by intro x; unfold add; omega) hv
  have hE := h v hw (E s) (Or.inl rfl)
  have hW := h v hw (W s) (Or.inr (Or.inl rfl))
  have hN := h v hw (N s) (Or.inr (Or.inr (Or.inl rfl)))
  have hS := h v hw (S s) (Or.inr (Or.inr (Or.inr rfl)))
  have := hv s
  simp only [add, ↓reduceIte, incoming] at this
  omega

/-- Only one star is needed. This theorem has no periodicity hypothesis. -/
theorem explosive_iff_drop {b : Field} (hb : Stable b) :
    Explosive b ↔ ∃ D, DropBound b O D := by
  constructor
  · rintro ⟨m,_,he⟩
    exact ⟨m-1,drop_of_explosion hb he⟩
  · rintro ⟨D,h⟩
    exact ⟨4*D+4,by omega,explosion_of_drop h (by omega)⟩

/-- The min of two upper witnesses is an upper witness. -/
theorem stab_min {b u v : Field} (hu : Stabilizer b u) (hv : Stabilizer b v) :
    Stabilizer b (fun x => min (u x) (v x)) := by
  intro x
  have hl := incoming_mono (u:=fun z => min (u z) (v z)) (v:=u) (fun z => Nat.min_le_left _ _) x
  have hr := incoming_mono (u:=fun z => min (u z) (v z)) (v:=v) (fun z => Nat.min_le_right _ _) x
  have a := hu x
  have c := hv x
  change b x + _ ≤ 4 * min (u x) (v x) + 3
  omega

theorem stab_shift {b v : Field} (hv : Stabilizer b v) (m : Nat) :
    Stabilizer b (fun x => v x + m) := by
  intro x
  have hw := hv x
  simp only [incoming] at hw ⊢
  omega

/-- Combining normalized profiles preserves all selected drops simultaneously. -/
theorem combine_drops {b u v : Field} (hu : Stabilizer b u) (hv : Stabilizer b v) (s : Site) :
    ∃ w, Stabilizer b w ∧ ∀ x, w s + u x ≥ u s + w x ∧ w s + v x ≥ v s + w x := by
  refine ⟨_,stab_min (stab_shift hu (v s)) (stab_shift hv (u s)),?_⟩
  intro x
  omega

def Reaches (b : Field) (s y : Site) (n : Nat) : Prop :=
  ∃ v, Stabilizer b v ∧ v y + n ≤ v s

/-- Finite-cut capacity formula. The four witnesses can be unrelated. -/
theorem capacity_cut {b : Field} (hb : Stable b) (s : Site) (m : Nat) :
    Survives b s m ↔ ∃ e w n t : Nat,
      Reaches b s (E s) e ∧ Reaches b s (W s) w ∧
      Reaches b s (N s) n ∧ Reaches b s (S s) t ∧ b s + m ≤ 3 + e + w + n + t := by
  constructor
  · rintro ⟨v,hv⟩
    let u : Field := fun z => min (v z) (v s)
    have hu : Stabilizer (add b s m) u := stab_add_truncate hb hv
    have g := stab_mono (b:=b) (c:=add b s m) (by intro x; unfold add; omega) hu
    have hux : ∀ x, u x ≤ u s := by intro x; unfold u; omega
    refine ⟨u s - u (E s), u s - u (W s), u s - u (N s), u s - u (S s),
      ⟨u,g,?_⟩,⟨u,g,?_⟩,⟨u,g,?_⟩,⟨u,g,?_⟩,?_⟩
    all_goals
      have h := hu s
      simp only [add,↓reduceIte,incoming] at h
      have := hux (E s)
      have := hux (W s)
      have := hux (N s)
      have := hux (S s)
      omega
  · rintro ⟨e,w,n,t,⟨ve,he,de⟩,⟨vw,hw,dw⟩,⟨vn,hn,dn⟩,⟨vt,ht,dt⟩,big⟩
    obtain ⟨a,ha,ca⟩ := combine_drops he hw s
    obtain ⟨c,hc,cc⟩ := combine_drops hn ht s
    obtain ⟨v,hv,cv⟩ := combine_drops ha hc s
    refine ⟨v,?_⟩
    intro x
    by_cases h : x = s
    · subst x
      simp only [add,↓reduceIte,incoming]
      have pe := (ca (E s)).1
      have pw := (ca (W s)).2
      have pn := (cc (N s)).1
      have pt := (cc (S s)).2
      have qe := (cv (E s)).1
      have qw := (cv (W s)).1
      have qn := (cv (N s)).2
      have qt := (cv (S s)).2
      omega
    · simpa [add,h] using hv x
end Arena
