import Arena.Representatives

/-!
For the zero phase, normalization can be done without detecting finite forts
or following cycles of residual tables.  Use the pointwise largest value
attained by admissible nonnegative perturbations of finite support.
-/
namespace Arena.Point

def Compact (h : Field) : Prop := ∃ r : Nat, ∀ x, r < radius x → h x = 0

def Raises (b h : Field) : Prop := ∀ x, b x + 4*h x ≤ incoming h x + 3

def Controlled (b : Field) (D : Nat) : Prop :=
  ∀ h, Compact h → Raises b h → ∀ x, h x ≤ D

def Recurrent (b : Field) : Prop :=
  ∀ F, Fort b F → ∀ r : Nat, ∃ x, F x = true ∧ r < radius x

def Saturated (b h : Field) : Prop :=
  (∀ x, ∃ u, Compact u ∧ Raises b u ∧ h x = u x) ∧
  (∀ u, Compact u → Raises b u → ∀ x, u x ≤ h x)

theorem radius_mem {x : Site} {r : Nat} (h : radius x ≤ r) : x ∈ fortSquare r :=
  (mem_fortSquare _ _).mpr (by unfold radius at h; omega)

theorem bound_list {α : Type} (f : α → Nat) (xs : List α) :
    ∃ B, ∀ x ∈ xs, f x ≤ B := by
  induction xs with
  | nil => exact ⟨0, by simp⟩
  | cons x xs ih =>
    obtain ⟨B,h⟩ := ih
    refine ⟨B + f x, ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl|e
    · omega
    · have := h y e
      omega

theorem controlled_of_oscillation {b : Field} {D : Nat} (bound : OscillationBound b D) :
    Controlled b D := by
  intro h hc hr x
  obtain ⟨r,cut⟩ := hc
  obtain ⟨B,hB⟩ := bound_list h (fortSquare r)
  have le (y : Site) : h y ≤ B := by
    by_cases small : radius y ≤ r
    · exact hB y (radius_mem small)
    · rw [cut y (by omega)]
      exact Nat.zero_le _
  have ok : Stabilizer b (fun y => B - h y) := by
    intro y
    have := hr y
    have := le y
    have := le (E y)
    have := le (W y)
    have := le (N y)
    have := le (S y)
    simp only [incoming] at *
    omega
  let z : Site := (r+1, 0)
  have zero := cut z (by simp only [z,radius]; omega)
  have := le x
  have cmp := bound _ ok z x
  omega

private theorem zero_raise {b : Field} (hb : Stable b) :
    Compact (fun _ => 0) ∧ Raises b (fun _ => 0) :=
  ⟨⟨0, by simp⟩, fun x => by simpa [incoming] using hb x⟩

theorem exists_saturated {b : Field} {D : Nat} (hb : Stable b) (ctl : Controlled b D) :
    ∃ h, Saturated b h ∧ ∀ x, h x ≤ D := by
  have ex (x : Site) := min_at (fun u => Compact u ∧ Raises b u)
      (fun u => D - u x) (fun _ => 0) (zero_raise hb)
  obtain ⟨z,hz⟩ := Classical.axiomOfChoice ex
  have high (x : Site) := ctl _ (hz x).1.1 (hz x).1.2 x
  refine ⟨fun x => z x x, ⟨fun x => ⟨z x, (hz x).1.1, (hz x).1.2, rfl⟩, ?_⟩, high⟩
  intro u hc hu x
  have := ctl u hc hu x
  have := high x
  have cmp := (hz x).2 u ⟨hc,hu⟩
  change D - z x x ≤ D - u x at cmp
  change u x ≤ z x x
  omega

theorem Saturated.raises {b h : Field} (sat : Saturated b h) : Raises b h := by
  intro x
  obtain ⟨u,hc,hu,e⟩ := sat.1 x
  rw [e]
  exact Nat.le_trans (hu x) (Nat.add_le_add_right (incoming_mono (sat.2 u hc hu) x) _)

theorem Saturated.period {b h : Field} (sat : Saturated b h) {z : Site} (per : Period b z) :
    Period h z := by
  have le (x z : Site) (hz : Period b z) : h (shift x z) ≤ h x := by
    obtain ⟨u,⟨r,cut⟩,hu,e⟩ := sat.1 (shift x z)
    let w : Field := fun y => u (shift y z)
    have hc : Compact w := by
      refine ⟨r+radius z, ?_⟩
      intro y hy
      exact cut _ (by simp only [shift,radius] at hy ⊢; omega)
    have hw : Raises b w := by
      intro y
      have := hu (shift y z)
      rw [hz, ← shift_inc] at this
      exact this
    rw [e]
    exact sat.2 w hc hw x
  intro x
  apply Nat.le_antisymm (le x z per)
  let d : Site := (-z.1,-z.2)
  have back (a : Site) : shift (shift a d) z = a := by
    apply Prod.ext <;> simp only [shift,d] <;> omega
  have inv : Period b d := by
    intro y
    rw [← per (shift y d), back]
  have result := le (shift x z) d inv
  rwa [shift_assoc, shift_comm z d, ← shift_assoc, back] at result

theorem Saturated.axial {b h : Field} (sat : Saturated b h) {p q : Nat}
    (per : Axial b p q) : Axial h p q :=
  fun x i j => sat.period (per.period i j) x

theorem Raises.maximum {b u v : Field} (hu : Raises b u) (hv : Raises b v) :
    Raises b (fun x => max (u x) (v x)) := by
  intro x
  have l := incoming_mono (u := u) (v := fun y => max (u y) (v y))
      (fun _ => Nat.le_max_left _ _) x
  have r := incoming_mono (u := v) (v := fun y => max (u y) (v y))
      (fun _ => Nat.le_max_right _ _) x
  have := hu x
  have := hv x
  change b x + 4 * max (u x) (v x) ≤ _
  omega

theorem Saturated.realize {b h : Field} (sat : Saturated b h) (xs : List Site) :
    ∃ u, Compact u ∧ Raises b u ∧ ∀ x ∈ xs, u x = h x := by
  induction xs with
  | nil =>
    obtain ⟨u,hc,hu,_⟩ := sat.1 O
    exact ⟨u,hc,hu,by simp⟩
  | cons x xs ih =>
    obtain ⟨u,⟨r,cut⟩,hu,e⟩ := sat.1 x
    obtain ⟨v,⟨s,endv⟩,hv,ev⟩ := ih
    refine ⟨_,⟨max r s,?_⟩,hu.maximum hv,?_⟩
    · intro y hy
      simp [cut y (by omega),endv y (by omega)]
    · intro y hy
      have := sat.2 u ⟨r,cut⟩ hu y
      have := sat.2 v ⟨s,endv⟩ hv y
      rcases List.mem_cons.mp hy with rfl|g
      · omega
      · have := ev y g
        omega

/-- A compact admissible increase of the saturated field is everywhere zero. -/
theorem Saturated.rigid {b h : Field} (sat : Saturated b h) {k : Field}
    (hc : Compact k) (raised : Raises b (fun x => h x + k x)) (x : Site) : k x = 0 := by
  obtain ⟨r,cut⟩ := hc
  obtain ⟨u,⟨s,fin⟩,hu,e⟩ := sat.realize (fortSquare (r+1))
  let v : Field := fun y => u y + k y
  have hv : Raises b v := by
    intro y
    by_cases inR : radius y ≤ r
    · have eq (z : Site) (hz : radius z ≤ r+1) : u z = h z := e _ (radius_mem hz)
      have a : u (E y) = h (E y) := eq _ (Nat.le_trans (radius_adj (.inl rfl)) (by omega))
      have c : u (W y) = h (W y) := eq _ (Nat.le_trans (radius_adj (.inr (.inl rfl))) (by omega))
      have d : u (N y) = h (N y) := eq _ (Nat.le_trans (radius_adj (.inr (.inr (.inl rfl)))) (by omega))
      have f : u (S y) = h (S y) := eq _ (Nat.le_trans (radius_adj (.inr (.inr (.inr rfl)))) (by omega))
      simpa only [v,incoming,eq y (by omega),a,c,d,f] using raised y
    · have cmp := incoming_mono (u := u) (v := v) (fun z => Nat.le_add_right _ _) y
      have := hu y
      show b y + 4*(u y + k y) ≤ _
      rw [cut y (by omega)]
      omega
  have cv : Compact v := ⟨max r s, fun y hy => by simp [v,fin y (by omega),cut y (by omega)]⟩
  by_cases a : radius x ≤ r
  · have := e x (radius_mem (by omega))
    have top := sat.2 v cv hv x
    unfold v at top
    omega
  · exact cut x (by omega)

theorem Saturated.nonnegative {b h : Field} (sat : Saturated b h) (x : Site) :
    incoming h x ≤ b x + 4*h x := by
  apply Nat.le_of_not_gt
  intro neg
  let k : Field := fun y => if y = x then 1 else 0
  have cv : Compact k := ⟨radius x,by
    intro y hy
    have ne : y ≠ x := fun e => by rw [e] at hy; omega
    simp [k,ne]⟩
  have raise : Raises b (fun y => h y + k y) := by
    intro y
    have cmp := incoming_mono (u := h) (v := fun z => h z + k z) (fun _ => Nat.le_add_right _ _) y
    by_cases eq : y = x
    · subst y
      change b x + 4*(h x + k x) ≤ _
      rw [show k x = 1 by simp [k]]
      omega
    · have := sat.raises y
      change b y + 4*(h y + k y) ≤ _
      rw [show k y = 0 by simp [k,eq]]
      omega
  have := sat.rigid cv raise x
  simp [k] at this

theorem Saturated.recurrent {b c h : Field} (sat : Saturated b h)
    (eq : ∀ x, b x + 4*h x = c x + incoming h x) : Recurrent c := by
  intro F fort r
  apply Classical.byContradiction
  intro no
  let k : Field := fun x => if F x then 1 else 0
  have fin : Compact k := ⟨r,fun x hx => by
    have ne : ¬ F x = true := fun e => no ⟨x,e,hx⟩
    simp [k,ne]⟩
  have raise : Raises b (fun y => h y + k y) := by
    intro y
    by_cases inF : F y = true
    · have one (z : Site) : k z + outside F z = 1 := by
        simp only [k,outside]; split <;> omega
      have up := eq y
      have quota := fort.2 y inF
      have ky : k y = 1 := by simp [k,inF]
      have := one (E y)
      have := one (W y)
      have := one (N y)
      have := one (S y)
      simp only [incoming] at up quota ⊢
      omega
    · have cmp := incoming_mono (u := h) (v := fun z => h z + k z) (fun _ => Nat.le_add_right _ _) y
      have := sat.raises y
      change b y + 4*(h y + k y) ≤ _
      rw [show k y = 0 by simp [k,inF]]
      omega
  obtain ⟨x,hx⟩ := fort.1
  have := sat.rigid fin raise x
  simp [k,hx] at this

theorem recurrent_normalization {b : Field} {p q D : Nat} (hb : Stable b)
    (per : Axial b p q) (ctl : Controlled b D) :
    ∃ c v : Field, Axial v p q ∧ (∀ x, v x ≤ D) ∧
      Represents b c v ∧ Stable c ∧ Recurrent c := by
  obtain ⟨h,sat,small⟩ := exists_saturated hb ctl
  let c : Field := fun x => b x + 4*h x - incoming h x
  have eq (x : Site) : b x + 4*h x = c x + incoming h x :=
    (Nat.sub_add_cancel (sat.nonnegative x)).symm
  have stable : Stable c := by
    intro x; have := sat.raises x; have := eq x; omega
  let v : Field := fun x => D-h x
  have pv : Axial v p q := fun x i j => congrArg (fun n => D-n) (sat.axial per x i j)
  refine ⟨c,v,pv,fun _ => Nat.sub_le _ _,?_,stable,sat.recurrent eq⟩
  intro x
  have := small x
  have := small (E x)
  have := small (W x)
  have := small (N x)
  have := small (S x)
  have e := eq x
  simp only [v,incoming] at e ⊢
  omega

end Arena.Point
