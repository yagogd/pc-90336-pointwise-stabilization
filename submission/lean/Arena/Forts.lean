import Arena.Envelope

/-!
# Binary activation and forts

A fort is a nonempty set in which at most `3 - b x` of the four physical
incidences at each member leave the set, expressed without truncated
subtraction. The binary process starts from a finite square, allowing
simultaneous activation in each round. It is separate from the physical clock.
-/
namespace Arena

abbrev Region := Site → Bool
def outside (F : Region) : Field := fun x => if F x then 0 else 1

def Fort (b : Field) (F : Region) : Prop :=
  (∃ x, F x = true) ∧ ∀ x, F x = true → b x + incoming (outside F) x ≤ 3

def HitsAll (b : Field) (seeds : List Site) : Prop :=
  ∀ F, Fort b F → ∃ x ∈ seeds, F x = true

/-- Binary first-activation process. All observations are evaluated by finite
recursion on a time and the four local incidences. -/
def binary (b : Field) (seeds : List Site) : Nat → Field
  | 0 => fun x => if x ∈ seeds then 1 else 0
  | t+1 => fun x =>
    if binary b seeds t x = 1 ∨ 4 ≤ b x + incoming (binary b seeds t) x then 1 else 0

def Activates (b : Field) (seeds : List Site) : Prop :=
  ∀ x, ∃ t, binary b seeds t x = 1

private theorem binary_succ (b : Field) (s : List Site) (t : Nat) (x : Site) :
    binary b s (t+1) x =
      if binary b s t x = 1 ∨ 4 ≤ b x + incoming (binary b s t) x then 1 else 0 := rfl

theorem binary_le_one (b : Field) (s : List Site) (t : Nat) (x : Site) :
    binary b s t x ≤ 1 := by cases t <;> simp only [binary] <;> split <;> omega

theorem binary_mono (b : Field) (s : List Site) {t m : Nat} (h : t ≤ m) (x : Site) :
    binary b s t x ≤ binary b s m x := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
    have := binary_le_one b s m x
    simp only [binary]
    split
    · omega
    · rename_i hn
      have hne := mt Or.inl hn
      omega

private theorem incoming_at {u v : Field} {x : Site}
    (h : ∀ y ∈ [E x, W x, N x, S x], u y ≤ v y) : incoming u x ≤ incoming v x :=
  Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (h (E x) (by simp))
    (h (W x) (by simp))) (h (N x) (by simp))) (h (S x) (by simp))

/-- Synchronize finitely many local threshold witnesses at a common time. -/
private theorem binary_sync (b : Field) (s : List Site) (v : Field) (xs : List Site)
    (h : ∀ y ∈ xs, ∃ t, v y ≤ binary b s t y) :
    ∃ t, ∀ y ∈ xs, v y ≤ binary b s t y := by
  induction xs with
  | nil => exact ⟨0, by simp⟩
  | cons x xs ih =>
    obtain ⟨m, hm⟩ := h x (by simp)
    obtain ⟨n, hn⟩ := ih (fun y hy => h y (by simp [hy]))
    refine ⟨max m n, ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact Nat.le_trans hm (binary_mono _ _ (Nat.le_max_left _ _) _)
    · exact Nat.le_trans (hn y hy) (binary_mono _ _ (Nat.le_max_right _ _) _)

theorem Fort.avoids {b : Field} {F : Region} {s : List Site} (hf : Fort b F)
    (miss : ¬ ∃ x ∈ s, F x = true) (t : Nat) (x : Site) :
    binary b s t x ≤ outside F x := by
  induction t generalizing x with
  | zero =>
    simp only [binary, outside]
    split <;> split
    · exact False.elim (miss ⟨x, by assumption, by assumption⟩)
    all_goals omega
  | succ t ih =>
    by_cases h : F x = true
    · have h0 := ih x
      have h1 := hf.2 x h
      have h2 := incoming_mono ih x
      simp only [outside, h, ↓reduceIte] at h0
      simp only [binary]
      split <;> omega
    · simpa only [outside, ite_eq_right h] using binary_le_one b s (t+1) x

theorem activates_iff_hits (b : Field) (s : List Site) : Activates b s ↔ HitsAll b s := by
  constructor
  · intro ac F hf
    apply Classical.byContradiction
    intro miss
    obtain ⟨x, hx⟩ := hf.1
    obtain ⟨t, ht⟩ := ac x
    have := hf.avoids miss t x
    simp [outside, hx, ht] at this
  · intro hits x
    classical
    apply Classical.byContradiction
    intro missed
    let F : Region := fun y => decide (¬ ∃ t, binary b s t y = 1)
    have inside (y : Site) : F y = true ↔ ¬ ∃ t, binary b s t y = 1 := by simp [F]
    have fort : Fort b F := by
      refine ⟨⟨x, (inside x).mpr missed⟩, ?_⟩
      intro z hz
      obtain ⟨t, h⟩ := binary_sync b s (outside F) [E z, W z, N z, S z] (by
        intro y _
        by_cases f : F y = true
        · exact ⟨0, by simp [outside, f]⟩
        · obtain ⟨k, hk⟩ := Classical.byContradiction (fun g => f ((inside y).mpr g))
          exact ⟨k, by simp [outside, f, hk]⟩)
      have nbrs := incoming_at (x := z) h
      have not4 : ¬ 4 ≤ b z + incoming (binary b s t) z := by
        intro enough
        exact (inside z).mp hz ⟨t+1, by simp [binary, enough]⟩
      omega
    obtain ⟨z, hz, hz'⟩ := hits F fort
    exact (inside z).mp hz' ⟨0, by simp [binary, hz]⟩

/-- Translate by the index `i` in period coordinates. -/
def moveBy (p q : Nat) (i x : Site) : Site := (x.1 + i.1 * p, x.2 + i.2 * q)

private theorem incoming_move (v : Field) (p q : Nat) (i x : Site) :
    incoming (fun z => v (moveBy p q i z)) x = incoming v (moveBy p q i x) := by
  simp only [incoming, moveBy, E, W, N, S]
  have f (a d : Int) : a + 1 + d = a + d + 1 := by omega
  have g (a d : Int) : a - 1 + d = a + d - 1 := by omega
  rw [f, g, f x.2, g x.2]

private theorem binary_move {b : Field} {s : List Site} {p q : Nat} (h : Axial b p q)
    (i : Site) (k : Nat) (moved : ∀ x ∈ s, binary b s k (moveBy p q i x) = 1)
    (t : Nat) (x : Site) :
    binary b s t x ≤ binary b s (k+t) (moveBy p q i x) := by
  induction t generalizing x with
  | zero =>
    simp only [binary]
    split
    · rename_i hx
      exact Nat.le_of_eq (moved _ hx).symm
    · exact Nat.zero_le _
  | succ t ih =>
    have hx := ih x
    have up := binary_le_one b s (k+t) (moveBy p q i x)
    have nbr := incoming_mono (v := fun y => binary b s (k+t) (moveBy p q i y)) ih x
    rw [incoming_move] at nbr
    have eq : b (moveBy p q i x) = b x := h x i.1 i.2
    change binary b s (t+1) x ≤ binary b s ((k+t)+1) (moveBy p q i x)
    rw [binary_succ b s t x, binary_succ b s (k+t) _, eq]
    split <;> split <;> omega

def fortSquare (r : Nat) : List Site :=
  (List.range (2*r+1)).flatMap fun (i : Nat) =>
    (List.range (2*r+1)).map fun (j : Nat) => ((i : Int) - r, (j : Int) - r)

theorem mem_fortSquare (r : Nat) (x : Site) :
    x ∈ fortSquare r ↔ x.1.natAbs ≤ r ∧ x.2.natAbs ≤ r := by
  simp only [fortSquare, List.mem_flatMap, List.mem_map, List.mem_range, Prod.ext_iff]
  constructor
  · rintro ⟨i, hi, j, hj, h1, h2⟩
    omega
  · rintro ⟨h1, h2⟩
    exact ⟨(x.1 + r).toNat, by omega, (x.2 + r).toNat, by omega, by omega, by omega⟩

def fourMoves : List Site := [E O, W O, N O, S O]

/-- A finite certificate. Check all four translates of one seed square. -/
def testSquare (b : Field) (p q r t : Nat) : Bool :=
  decide (p ≤ r ∧ q ≤ r) &&
    ((fourMoves.flatMap fun i => (fortSquare r).map (moveBy p q i)).all fun x =>
      decide (binary b (fortSquare r) t x = 1))

theorem testSquare_spec (b : Field) (p q r t : Nat) :
    testSquare b p q r t = true ↔ p ≤ r ∧ q ≤ r ∧
      ∀ i ∈ fourMoves, ∀ x ∈ fortSquare r, binary b (fortSquare r) t (moveBy p q i x) = 1 := by
  simp only [testSquare, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨⟨hp, hq⟩, h⟩
    exact ⟨hp, hq, fun i hi x hx => h _ ⟨i, hi, x, hx, rfl⟩⟩
  · rintro ⟨hp, hq, h⟩
    refine ⟨⟨hp, hq⟩, ?_⟩
    rintro _ ⟨i, hi, x, hx, rfl⟩
    exact h i hi x hx

theorem testSquare_activates {b : Field} {p q r t : Nat} (h : Axial b p q)
    (hp : 0 < p) (hq : 0 < q) (test : testSquare b p q r t = true) :
    Activates b (fortSquare r) := by
  obtain ⟨pr, qr, moves⟩ := (testSquare_spec _ _ _ _ _).mp test
  let s := fortSquare r
  let fired (x : Site) := ∃ k, binary b s k x = 1
  have advance (i : Site) (hi : i ∈ fourMoves) (x : Site) (hx : fired x) :
      fired (moveBy p q i x) := by
    obtain ⟨k, hk⟩ := hx
    have h1 := binary_move h i t (moves i hi) k x
    have h2 := binary_le_one b s (t+k) (moveBy p q i x)
    refine ⟨t+k, ?_⟩
    change binary b s k x ≤ _ at h1
    unfold s at *
    omega
  have all (y : Site) (hy : y ∈ s) (i : Site) : fired (moveBy p q i y) := by
    apply site_induction (fun j => fired (moveBy p q j y)) (a := O) _ _ i
    · exact ⟨0, by simp [moveBy, O, binary, hy]⟩
    · intro j hj
      have e := advance (E O) (by simp [fourMoves]) _ hj
      have w := advance (W O) (by simp [fourMoves]) _ hj
      have n := advance (N O) (by simp [fourMoves]) _ hj
      have a := advance (S O) (by simp [fourMoves]) _ hj
      simpa only [moveBy, E, W, N, S, O, Int.add_mul, Int.sub_mul, Int.zero_mul,
        Int.one_mul, Int.add_zero, Int.zero_add, Int.add_assoc, Int.sub_eq_add_neg,
        Int.neg_mul] using
        And.intro e (And.intro w (And.intro n a))
  intro x
  have h1 := residue_lt x.1 hp
  have h2 := residue_lt x.2 hq
  have base : ((residue x.1 p : Int), (residue x.2 q : Int)) ∈ s :=
    (mem_fortSquare _ _).mpr ⟨by omega, by omega⟩
  have close := all _ base (x.1 / p, x.2 / q)
  simp only [moveBy, residue_expand _ hp, residue_expand _ hq] at close
  exact close

/-- For a square covering representatives, the finite certificate exists
exactly when the square meets every fort. -/
theorem testSquare_iff_hits {b : Field} {p q r : Nat} (h : Axial b p q)
    (hp : 0 < p) (hq : 0 < q) (pr : p ≤ r) (qr : q ≤ r) :
    (∃ t, testSquare b p q r t = true) ↔ HitsAll b (fortSquare r) := by
  rw [← activates_iff_hits]
  constructor
  · rintro ⟨t, test⟩
    exact testSquare_activates h hp hq test
  · intro ac
    let xs := fourMoves.flatMap fun i => (fortSquare r).map (moveBy p q i)
    obtain ⟨t, ht⟩ := binary_sync b (fortSquare r) (fun _ => 1) xs (by
      intro y _
      obtain ⟨k, hk⟩ := ac y
      exact ⟨k, Nat.le_of_eq hk.symm⟩)
    refine ⟨t, (testSquare_spec _ _ _ _ _).mpr ⟨pr, qr, ?_⟩⟩
    intro i hi x hx
    have mem : moveBy p q i x ∈ xs :=
      List.mem_flatMap.mpr ⟨i, hi, List.mem_map.mpr ⟨x, hx, rfl⟩⟩
    exact Nat.le_antisymm (binary_le_one _ _ _ _) (ht _ mem)

/-! ## Uniform bounds for all stabilizers, including unbounded candidates -/

def OscillationBound (b : Field) (D : Nat) : Prop :=
  ∀ v, Stabilizer b v → ∀ x y, v x ≤ v y + D

theorem min_fort {b v : Field} (hv : Stabilizer b v) {z : Site} (hz : ∀ x, v z ≤ v x) :
    Fort b (fun x => decide (v x = v z)) := by
  let F : Region := fun x => decide (v x = v z)
  have le (x : Site) : v z + outside F x ≤ v x := by
    by_cases h : v x = v z
    · simp [outside, F, h]
    · have := hz x
      simp only [outside, F, decide_eq_true_eq, ite_eq_right h]
      omega
  refine ⟨⟨z, by simp⟩, ?_⟩
  intro x hx
  have eq := of_decide_eq_true hx
  have upper := hv x
  have lower := incoming_mono (u := fun y => v z + outside F y) le x
  change b x + incoming (outside F) x ≤ 3
  simp only [incoming] at upper lower ⊢
  omega

private theorem normalize_zero {b v : Field} (hv : Stabilizer b v) {z : Site}
    (hz : ∀ x, v z ≤ v x) : Stabilizer (fun _ => 0) (fun x => v x - v z) := by
  intro x
  have up := hv x
  have a := hz (E x)
  have c := hz (W x)
  have d := hz (N x)
  have e := hz (S x)
  simp only [incoming] at up ⊢
  omega

theorem toll_zero_pow (r : Nat) : toll r 0 + 1 = 4^r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [toll, Nat.pow_succ]
    omega

/-- Every fort meets the same square. Every minimizer set of a stabilizer
therefore meets each translate by a period. After normalization a minimum
within distance D bounds the centre by 4^D - 1. -/
theorem HitsAll.oscillation {b : Field} {p q r : Nat} (hits : HitsAll b (fortSquare r))
    (h : Axial b p q) (hp : 0 < p) (hq : 0 < q) :
    OscillationBound b (toll (2*r+p+q) 0) := by
  intro v hv x y
  obtain ⟨a, d, small, period, equality⟩ := h.representative hp hq x
  let w : Field := fun i => v (shift i d)
  have hw : Stabilizer b w := stab_translate hv period
  obtain ⟨z, _, least⟩ := min_at (fun _ : Site => True) w O trivial
  have low (i : Site) : w z ≤ w i := least i trivial
  obtain ⟨i, hi, hit⟩ := hits _ (min_fort hw low)
  have atMin : w i = w z := of_decide_eq_true hit
  obtain ⟨si, ti⟩ := (mem_fortSquare _ _).mp hi
  let j : Site := (i.1-a.1, i.2-a.2)
  have dist : radius j ≤ 2*r+p+q := by
    simp only [radius, j] at small ⊢
    omega
  have ji : shift j a = i := by simp [shift, j]
  have zero := normalize_zero hw low
  have centered := stab_translate zero (z := a) (fun _ => rfl)
  have up := to_origin centered j (2*r+p+q) 0 dist (by simp [ji, atMin])
  have down : w z ≤ v y := by
    have := low (y.1-d.1,y.2-d.2)
    simpa [w, shift] using this
  change w (shift O a) - w z ≤ _ at up
  rw [O_shift] at up
  have eq : w a = v x := congrArg v equality.symm
  omega

theorem testSquare_bound {b : Field} {p q r t : Nat} (h : Axial b p q)
    (hp : 0 < p) (hq : 0 < q) (test : testSquare b p q r t = true) :
    OscillationBound b (toll (2*r+p+q) 0) :=
  ((activates_iff_hits _ _).mp (testSquare_activates h hp hq test)).oscillation h hp hq

theorem OscillationBound.gradient {b : Field} {D : Nat} (bound : OscillationBound b D) :
    GradientBound b D := fun x v hv y _ => bound v hv x y

theorem OscillationBound.explosive {b : Field} {D : Nat} (bound : OscillationBound b D) :
    Explosive b :=
  ⟨4*D+4, by omega, explosion_of_drop (bound.gradient O) (by omega)⟩

/-- A single bound independent of the additional configuration and of the
site, with no bound on total work. -/
theorem OscillationBound.uniform {b : Field} {D : Nat} (bound : OscillationBound b D)
    (c : Field) (h : ∀ x, b x ≤ c x) (stable : ¬ Explodes c) (x : Site) (t : Nat) :
    count c t x ≤ D := by
  obtain ⟨u, hu⟩ := odometer_of_not_explodes stable
  obtain ⟨z, hz⟩ := hu.has_zero
  have upper := bound u (stab_mono h hu.1) x z
  have reach := least_action hu.1 t x
  omega

/-- Change representatives by any bounded integral potential. Only the
potential, not the tested stabilizer, needs an a priori bound. -/
theorem OscillationBound.transport {b c p : Field} {D M : Nat}
    (bound : OscillationBound c D) (small : ∀ x, p x ≤ M)
    (eq : ∀ x, b x + incoming p x = c x + 4 * p x) : OscillationBound b (D + M) := by
  intro u hu x y
  let v : Field := fun i => u i + M - p i
  have hv : Stabilizer c v := by
    intro i
    have h := hu i
    have e := eq i
    have s := small i
    have a := small (E i)
    have f := small (W i)
    have g := small (N i)
    have k := small (S i)
    simp only [incoming, v] at h e ⊢
    omega
  have upper := bound v hv x y
  have sx := small x
  have sy := small y
  unfold v at upper
  omega

def certifiedSquare (a : Input) (r t : Nat) : Bool :=
  testSquare (background a) (width a) (height a) r t

theorem certifiedSquare_sound {a : Input} {r t : Nat} (test : certifiedSquare a r t = true) :
    OscillationBound (background a) (toll (2*r+width a+height a) 0) ∧
      Explosive (background a) := by
  have h := testSquare_bound (background_axial a) (Nat.succ_pos _) (Nat.succ_pos _) test
  exact ⟨h, h.explosive⟩

end Arena
