import Arena.Core
namespace Arena

theorem step_mono {b c u v : Field} (h : ∀ x, b x ≤ c x) (g : ∀ x, u x ≤ v x)
    (x : Site) : step b u x ≤ step c v x := by
  have := incoming_mono g x
  have hx := h x
  have gx := g x
  unfold step enabled
  split <;> split <;> omega

theorem count_le {b c : Field} (h : ∀ x, b x ≤ c x) (t : Nat) (x : Site) :
    count b t x ≤ count c t x := by
  induction t generalizing x with
  | zero => exact Nat.le_refl _
  | succ t ih => exact step_mono h ih x

theorem least_action {b v : Field} (hv : Stabilizer b v) (t : Nat) (x : Site) :
    count b t x ≤ v x := by
  induction t generalizing x with
  | zero => exact Nat.zero_le _
  | succ t ih =>
    have h := step_mono (b:=b) (c:=b) (fun z => Nat.le_refl (b z)) ih x
    have hn : ¬enabled b v x := by
      have := hv x
      unfold enabled
      omega
    simpa only [count, step, ite_eq_right hn] using h

private theorem int_cross (p : Int → Prop) (a : Int) (ha : p a)
    (up : ∀ z, p z → p (z+1)) (dn : ∀ z, p z → p (z-1)) (b : Int) : p b := by
  have pos : ∀ n : Nat, p (a + (n:Int)) := by
    intro n
    induction n with
    | zero => simpa
    | succ n ih => 
      rw [show a + (↑(n+1):Int) = a + n + 1 by omega]
      exact up _ ih
  have neg : ∀ n : Nat, p (a - (n:Int)) := by
    intro n
    induction n with
    | zero => simpa
    | succ n ih =>
      rw [show a - (↑(n+1):Int) = a - n - 1 by omega]
      exact dn _ ih
  by_cases hab : a ≤ b
  · have hh := pos (b-a).toNat
    rwa [show a + (↑(b-a).toNat:Int) = b by omega] at hh
  · have hh := neg (a-b).toNat
    rwa [show a - (↑(a-b).toNat:Int) = b by omega] at hh

theorem site_induction (P : Site → Prop) {a : Site} (ha : P a)
    (hop : ∀ x, P x → P (E x) ∧ P (W x) ∧ P (N x) ∧ P (S x))
    (y : Site) : P y := by
  have hor := int_cross (fun i => P (i,a.2)) a.1 ha
    (fun z hz => (hop _ hz).1) (fun z hz => (hop _ hz).2.1) y.1
  exact int_cross (fun j => P (y.1,j)) a.2 hor
    (fun z hz => (hop _ hz).2.2.1) (fun z hz => (hop _ hz).2.2.2) y.2

private theorem attained (f : Nat → Nat) (n : Nat) (h : ∀ t, f t ≤ n) :
    ∃ t, ∀ j, f j ≤ f t := by
  induction n with
  | zero => exact ⟨0, fun j => Nat.le_trans (h j) (Nat.zero_le _)⟩
  | succ n ih =>
    by_cases ex : ∃ t, f t = n+1
    · obtain ⟨t, ht⟩ := ex
      exact ⟨t, fun j => ht.symm ▸ h j⟩
    · apply ih
      intro t
      have ne : f t ≠ n+1 := fun e => ex ⟨t,e⟩
      have := h t
      omega

theorem bound_exists {b : Field} {x : Site} (h : ¬ InfiniteAt b x) :
    ∃ t, ∀ j, count b j x ≤ count b t x := by
  unfold InfiniteAt at h
  have ex : ∃ n, ¬ ∃ t, n ≤ count b t x := by
    apply Classical.byContradiction
    intro he
    exact h (fun n => Classical.byContradiction (fun hno => he ⟨n,hno⟩))
  obtain ⟨n, hn⟩ := ex
  apply attained _ n
  intro t
  have hh : ¬ n ≤ count b t x := fun e => hn ⟨t,e⟩
  omega

private theorem infinite_of_incoming {b : Field} {x y : Site}
    (h : InfiniteAt b x) (e : ∀ v : Field, v x ≤ incoming v y) : InfiniteAt b y := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨t, ht⟩ := bound_exists hn
  obtain ⟨s, hs⟩ := h (4 * count b t y + 4)
  let r := max t s
  have hd : count b r y = count b t y :=
    Nat.le_antisymm (ht r) (count_mono b (Nat.le_max_left t s) y)
  have he : enabled b (count b r) y := by
    unfold enabled
    have hi := e (count b r)
    have hx : count b s x ≤ count b r x := count_mono b (Nat.le_max_right t s) x
    omega
  have hh := ht (r+1)
  rw [count, step, ite_eq_left he] at hh
  omega

theorem propagates {b : Field} {x : Site} (h : InfiniteAt b x) : Explodes b := by
  apply site_induction (InfiniteAt b) h
  intro z hz
  have we : W (E z) = z := by simp [E,W]
  have ew : E (W z) = z := by simp [E,W]
  have sn : S (N z) = z := by simp [N,S]
  have ns : N (S z) = z := by simp [N,S]
  refine ⟨infinite_of_incoming hz ?_, infinite_of_incoming hz ?_,
    infinite_of_incoming hz ?_, infinite_of_incoming hz ?_⟩
  all_goals
    intro v
    simp only [incoming, we, ew, sn, ns]
    omega

/-- A physical odometer with finite coordinates, together with actual times of attainment. -/
def Odometer (b u : Field) : Prop :=
  Stabilizer b u ∧ ∀ x, ∃ t, count b t x = u x

theorem odometer_of_not_explodes {b : Field} (h : ¬ Explodes b) : ∃ u, Odometer b u := by
  have ex : ∀ x, ∃ t, ∀ j, count b j x ≤ count b t x :=
    fun _ => bound_exists (fun inf => h (propagates inf))
  obtain ⟨T, ht⟩ := Classical.axiomOfChoice ex
  let u : Field := fun x => count b (T x) x
  have at_time : ∀ z r, T z ≤ r → count b r z = u z :=
    fun z r hr => Nat.le_antisymm (ht z r) (count_mono b hr z)
  refine ⟨u, ?_, fun x => ⟨T x,rfl⟩⟩
  intro x
  let r := max (T x) (max (max (T (E x)) (T (W x))) (max (T (N x)) (T (S x))))
  have hx := at_time x r (by unfold r; omega)
  have hi : incoming (count b r) x = incoming u x := by
    unfold incoming
    rw [at_time (E x) r (by unfold r; omega), at_time (W x) r (by unfold r; omega),
        at_time (N x) r (by unfold r; omega), at_time (S x) r (by unfold r; omega)]
  have he : ¬ enabled b (count b r) x := by
    intro he
    have hh : count b (r+1) x ≤ u x := ht x (r+1)
    rw [count, step, ite_eq_left he] at hh
    omega
  unfold enabled at he
  omega

theorem no_explosion_iff {b : Field} : ¬ Explodes b ↔ ∃ v, Stabilizer b v := by
  constructor
  · intro hn
    obtain ⟨u, hu⟩ := odometer_of_not_explodes hn
    exact ⟨u, hu.1⟩
  · rintro ⟨v,hv⟩ h
    obtain ⟨t,ht⟩ := h O (v O + 1)
    have := least_action hv t O
    omega

theorem explodes_iff {b : Field} : Explodes b ↔ ¬ ∃ v, Stabilizer b v :=
  ⟨fun h ex => no_explosion_iff.mpr ex h, fun h =>
   Classical.byContradiction (fun n => h (no_explosion_iff.mp n))⟩

theorem Odometer.le {b u v : Field} (hu : Odometer b u) (hv : Stabilizer b v) (x : Site) :
    u x ≤ v x := by
  obtain ⟨t,ht⟩ := hu.2 x
  rw [← ht]
  exact least_action hv _ _

theorem Odometer.has_zero {b u : Field} (hu : Odometer b u) : ∃ z, u z = 0 := by
  apply Classical.byContradiction
  intro hn
  have hp (x : Site) : 0 < u x := Nat.pos_of_ne_zero (fun e => hn ⟨x,e⟩)
  have hv : Stabilizer b (fun x => u x - 1) := by
    intro x
    have hh := hu.1 x
    simp only [incoming] at hh ⊢
    have h0 := hp x
    have h1 := hp (E x)
    have h2 := hp (W x)
    have h3 := hp (N x)
    have h4 := hp (S x)
    omega
  have := hu.le hv O
  have hh := hp O
  omega

theorem levine_dichotomy (b : Field) :
    Explodes b ∨ ((∀ x, ∃ n, ∀ t, count b t x ≤ n) ∧ ∃ x, ∀ t, count b t x = 0) := by
  by_cases h : Explodes b
  · exact Or.inl h
  obtain ⟨u,hu⟩ := odometer_of_not_explodes h
  obtain ⟨x,hx⟩ := hu.has_zero
  refine Or.inr ⟨fun y => ⟨u y,fun t => least_action hu.1 t y⟩, x, ?_⟩
  intro t
  have := least_action hu.1 t x
  omega
end Arena
