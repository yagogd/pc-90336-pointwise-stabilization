import Arena.Core

/-!
# Physical finite words on the full square lattice

A word lists the toppled sites in chronological order. A move consumes four
chips and sends one to each of the four physical neighbours. Legality is tested
on the evolving chip configuration independently of the parallel clock.

`realize_count` realizes a parallel time on an arbitrary finite list of sites,
with equality at all requested sites simultaneously and a global upper bound.
The converse `Legal.le_count_length` dominates a whole legal history at its
length. No stability, periodicity or finiteness of the initial support is used.
-/
namespace Arena

/-- Number of occurrences of each site in the word. -/
def visits (w : List Site) : Field := fun x => w.count x

@[simp] theorem visits_nil (x : Site) : visits [] x = 0 := by
  simp [visits]

theorem visits_snoc (w : List Site) (x y : Site) :
    visits (w ++ [x]) y = visits w y + if y = x then 1 else 0 := by
  by_cases h : y = x
  · subst y
    simp [visits, List.count_append]
  · simp [visits, List.count_append, h, Ne.symm h]

theorem visits_le_snoc (w : List Site) (x y : Site) :
    visits w y ≤ visits (w ++ [x]) y := by
  rw [visits_snoc]
  exact Nat.le_add_right _ _

/-- Chips sent from `x` to `y` by one toppling, with four separate incidences. -/
def sent (x y : Site) : Nat :=
  (if y = E x then 1 else 0) + (if y = W x then 1 else 0) +
  (if y = N x then 1 else 0) + (if y = S x then 1 else 0)

/-- The subtraction is exact whenever the source has at least four chips. -/
def topple (b : Field) (x : Site) : Field :=
  fun y => (b y - (if y = x then 4 else 0)) + sent x y

/-- Direct execution, reading the list from left to right. -/
def chips (b : Field) (w : List Site) : Field := w.foldl topple b

/-- Only execute a move when the current source actually has four chips. -/
inductive Legal (b : Field) : List Site → Prop where
  | nil : Legal b []
  | snoc {w : List Site} {x : Site} :
      Legal b w → 4 ≤ chips b w x → Legal b (w ++ [x])

private theorem e_recip (x y : Site) : E y = x ↔ y = W x := by
  simp only [E, W, Prod.ext_iff]
  omega

private theorem w_recip (x y : Site) : W y = x ↔ y = E x := by
  simp only [E, W, Prod.ext_iff]
  omega

private theorem n_recip (x y : Site) : N y = x ↔ y = S x := by
  simp only [N, S, Prod.ext_iff]
  omega

private theorem s_recip (x y : Site) : S y = x ↔ y = N x := by
  simp only [N, S, Prod.ext_iff]
  omega

theorem incoming_snoc (w : List Site) (x y : Site) :
    incoming (visits (w ++ [x])) y = incoming (visits w) y + sent x y := by
  simp only [incoming, visits_snoc, e_recip, w_recip, n_recip, s_recip, sent]
  omega

/-- Exact mass balance at every physical site, including the source. -/
theorem Legal.balance {b : Field} {w : List Site} (h : Legal b w) (y : Site) :
    chips b w y + 4 * visits w y = b y + incoming (visits w) y := by
  induction h with
  | nil => simp [chips, incoming]
  | @snoc w x _ enough ih =>
    have replay : chips b (w ++ [x]) = topple (chips b w) x := by
      simp [chips, List.foldl_append]
    rw [replay, topple, visits_snoc, incoming_snoc]
    by_cases hxy : y = x
    · subst y
      simp only [ite_true]
      omega
    · simp only [ite_eq_right hxy]
      omega

theorem Legal.can_topple_iff {b : Field} {w : List Site} (h : Legal b w) (x : Site) :
    4 ≤ chips b w x ↔ enabled b (visits w) x := by
  have bal := h.balance x
  unfold enabled
  omega

theorem Legal.extend {b : Field} {w : List Site} {x : Site} (h : Legal b w)
    (he : enabled b (visits w) x) : Legal b (w ++ [x]) :=
  h.snoc ((h.can_topple_iff x).mpr he)

/-- Even if many sites topple in a single parallel step, a legal move can only
advance a site that has already caught up with the current parallel count if
the parallel step advances it as well. -/
theorem Legal.le_count_length {b : Field} {w : List Site} (h : Legal b w) :
    ∀ x, visits w x ≤ count b w.length x := by
  induction h with
  | nil => intro x; simp [count]
  | @snoc w y hw enough ih =>
    intro x
    rw [visits_snoc, List.length_append, List.length_singleton]
    have prior := ih x
    have mono := count_succ_ge b w.length x
    by_cases hxy : x = y
    · subst y
      rw [ite_eq_left rfl]
      have he := (hw.can_topple_iff x).mp enough
      have hi := incoming_mono ih x
      by_cases hh : enabled b (count b w.length) x
      · rw [count, step, ite_eq_left hh]
        omega
      · unfold enabled at he hh
        omega
    · rw [ite_eq_right hxy]
      omega

/-- The causal predecessors needed for a finite set of observations. -/
def dependencies (xs : List Site) : List Site :=
  xs.flatMap fun x => [x, E x, W x, N x, S x]

private theorem cover_dependencies {xs : List Site} {x : Site} (hx : x ∈ xs)
    {y : Site} (hy : y ∈ [x, E x, W x, N x, S x]) : y ∈ dependencies xs :=
  List.mem_flatMap.mpr ⟨x, hx, hy⟩

/-- Fill one round, skipping a site if the requested count was already reached.
The input word can have arbitrary extra moves within the upper bound. -/
private theorem fill_round (b : Field) (t : Nat) (xs : List Site) (w : List Site)
    (hw : Legal b w) (upper : ∀ y, visits w y ≤ count b (t+1) y)
    (lower : ∀ y ∈ dependencies xs, count b t y ≤ visits w y) :
    ∃ v, Legal b v ∧ (∀ y, visits w y ≤ visits v y) ∧
      (∀ y, visits v y ≤ count b (t+1) y) ∧ (∀ y ∈ xs, visits v y = count b (t+1) y) := by
  induction xs with
  | nil => exact ⟨w, hw, fun _ => Nat.le_refl _, upper, by simp⟩
  | cons x xs ih =>
    obtain ⟨v, hv, old, bound, doneTail⟩ := ih (by
      intro y hy
      apply lower
      simp only [dependencies, List.flatMap_cons, List.mem_append] at *
      exact Or.inr hy)
    by_cases reached : visits v x = count b (t+1) x
    · refine ⟨v, hv, old, bound, ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact reached
      · exact doneTail y hy
    have star : ∀ y ∈ [x, E x, W x, N x, S x], count b t y ≤ visits v y := by
      intro y hy
      exact Nat.le_trans (lower y (cover_dependencies (by simp) hy)) (old y)
    have center := star x (by simp)
    have nbrs : incoming (count b t) x ≤ incoming (visits v) x :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (star (E x) (by simp))
        (star (W x) (by simp))) (star (N x) (by simp))) (star (S x) (by simp))
    have advance : visits v x + 1 = count b (t+1) x ∧ enabled b (visits v) x := by
      have high := bound x
      rw [count, step] at reached high ⊢
      split at high <;> rename_i h
      · rw [ite_eq_left h] at reached ⊢
        unfold enabled at h ⊢
        omega
      · rw [ite_eq_right h] at reached
        omega
    refine ⟨v ++ [x], hv.extend advance.2, fun y => Nat.le_trans (old y)
      (visits_le_snoc v x y), ?_, ?_⟩
    · intro y
      rw [visits_snoc]
      split
      · subst y; exact Nat.le_of_eq advance.1
      · exact bound y
    · intro y hy
      rw [visits_snoc]
      split
      · subst y; exact advance.1
      · rename_i hne
        exact doneTail y ((List.mem_cons.mp hy).resolve_left hne)

/-- Exact simultaneous simulation on a finite observation set. There is no
global finite-support hypothesis on the legal move set of any round. -/
theorem realize_count (b : Field) (t : Nat) (xs : List Site) :
    ∃ w, Legal b w ∧ (∀ y, visits w y ≤ count b t y) ∧
      ∀ y ∈ xs, visits w y = count b t y := by
  induction t generalizing xs with
  | zero => exact ⟨[], .nil, by simp [count], by simp [count]⟩
  | succ t ih =>
    obtain ⟨w, hw, bound, exactStar⟩ := ih (dependencies xs)
    obtain ⟨v, hv, _, upper, doneAll⟩ :=
      fill_round b t xs w hw (fun y => Nat.le_trans (bound y) (count_succ_ge b t y))
        (fun y hy => Nat.le_of_eq (exactStar y hy).symm)
    exact ⟨v, hv, upper, doneAll⟩

/-- Equality of all finite simultaneous lower cuts of the two odometers. -/
theorem words_iff_count (b : Field) (xs : List Site) (k : Field) :
    (∃ w, Legal b w ∧ ∀ x ∈ xs, k x ≤ visits w x) ↔
    (∃ t, ∀ x ∈ xs, k x ≤ count b t x) := by
  constructor
  · rintro ⟨w, hw, lower⟩
    exact ⟨w.length, fun x hx => Nat.le_trans (lower x hx) (hw.le_count_length x)⟩
  · rintro ⟨t, lower⟩
    obtain ⟨w, hw, _, eq⟩ := realize_count b t xs
    exact ⟨w, hw, fun x hx => (eq x hx).symm ▸ lower x hx⟩

theorem word_threshold_iff_count (b : Field) (x : Site) (k : Nat) :
    (∃ w, Legal b w ∧ k ≤ visits w x) ↔ ∃ t, k ≤ count b t x := by
  simpa using words_iff_count b [x] (fun _ => k)

def WordInfiniteAt (b : Field) (x : Site) : Prop :=
  ∀ k : Nat, ∃ w, Legal b w ∧ k ≤ visits w x

def WordExplodes (b : Field) : Prop := ∀ x, WordInfiniteAt b x

def WordExplosive (b : Field) : Prop := ∃ m : Nat, 0 < m ∧ WordExplodes (add b O m)

theorem wordInfiniteAt_iff (b : Field) (x : Site) : WordInfiniteAt b x ↔ InfiniteAt b x :=
  forall_congr' (word_threshold_iff_count b x)

theorem wordExplodes_iff (b : Field) : WordExplodes b ↔ Explodes b :=
  forall_congr' (wordInfiniteAt_iff b)

theorem wordExplosive_iff (b : Field) : WordExplosive b ↔ Explosive b := by
  simp only [WordExplosive, Explosive, wordExplodes_iff]

end Arena
