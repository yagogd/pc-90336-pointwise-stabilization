import Arena.Words
import Arena.Dynamics

/-!
# Fair executions, including histories that stop

A history gives an increasing sequence of legal finite words, allowing
arbitrarily large finite batches and empty batches. Fairness quantifies over
*every* prefix, including those strictly inside a batch. A site enabled at a
prefix must subsequently be fired. This condition is equivalent to reaching
the visit vector of every legal word, in the sense of componentwise domination.

The explicit construction scans successively larger squares. It neither needs
a decision of global stability nor a choice of a first site from an infinite
set of enabled sites. In particular there always exists a fair history.
-/
namespace Arena

theorem visits_le_prefix {v w : List Site} (h : List.IsPrefix v w) (x : Site) :
    visits v x ≤ visits w x := by
  obtain ⟨suffix, rfl⟩ := h
  simp only [visits, List.count_append]
  exact Nat.le_add_right _ _

theorem Legal.of_prefix {b : Field} {v w : List Site} (hw : Legal b w)
    (h : List.IsPrefix v w) : Legal b v := by
  induction hw with
  | nil =>
    have hv := h.eq_of_length_le (Nat.zero_le _)
    rw [hv]
    exact .nil
  | @snoc w x hw he ih =>
    by_cases len : v.length ≤ w.length
    · exact ih (List.prefix_of_prefix_length_le h (List.prefix_append _ [x]) len)
    · have eq := h.eq_of_length_le (by simp only [List.length_append, List.length_singleton]; omega)
      rw [eq]
      exact hw.snoc he

/-- With the same emission count at the centre, extra firings elsewhere
cannot disable a legal move. -/
theorem Legal.persist {b : Field} {v w : List Site} {x : Site}
    (hv : Legal b v) (hw : Legal b w) (h : ∀ y, visits v y ≤ visits w y)
    (eq : visits v x = visits w x) (he : 4 ≤ chips b v x) : 4 ≤ chips b w x := by
  have first := (hv.can_topple_iff x).mp he
  apply (hw.can_topple_iff x).mpr
  have hi := incoming_mono h x
  unfold enabled at first ⊢
  omega

/-- A word can be extended to the pointwise maximum of its visit vector
and that of any other legal word. The second word need not extend the first. -/
theorem Legal.merge {b : Field} {v w : List Site} (hv : Legal b v) (hw : Legal b w) :
    ∃ u, List.IsPrefix v u ∧ Legal b u ∧
      ∀ x, visits u x = max (visits v x) (visits w x) := by
  induction hw with
  | nil => exact ⟨v, List.prefix_refl _, hv, by simp⟩
  | @snoc w x hw he ih =>
    obtain ⟨u, hp, hu, eq⟩ := ih
    have ge : ∀ y, visits w y ≤ visits u y := fun y => by rw [eq]; exact Nat.le_max_right _ _
    by_cases same : visits w x = visits u x
    · have en := hw.persist hu ge same he
      refine ⟨u ++ [x], hp.trans (List.prefix_append _ _), hu.snoc en, ?_⟩
      intro y
      rw [visits_snoc, visits_snoc]
      split
      · subst y
        have := eq x
        omega
      · exact eq y
    · refine ⟨u, hp, hu, ?_⟩
      intro y
      rw [visits_snoc]
      split
      · subst y
        have := eq x
        omega
      · exact eq y

structure History (b : Field) where
  trace : Nat → List Site
  start : trace 0 = []
  next : ∀ n, List.IsPrefix (trace n) (trace (n+1))
  legal : ∀ n, Legal b (trace n)

namespace History
variable {b : Field}

def Fair (H : History b) : Prop :=
  ∀ n w, List.IsPrefix w (H.trace n) → ∀ x, 4 ≤ chips b w x →
    ∃ m, n ≤ m ∧ visits w x < visits (H.trace m) x

def Cofinal (H : History b) : Prop :=
  ∀ w, Legal b w → ∃ t, ∀ x, visits w x ≤ visits (H.trace t) x

theorem prefix_mono (H : History b) {n m : Nat} (h : n ≤ m) :
    List.IsPrefix (H.trace n) (H.trace m) := by
  induction h with
  | refl => exact List.prefix_refl _
  | step h ih => exact ih.trans (H.next _)

theorem visits_mono (H : History b) {n m : Nat} (h : n ≤ m) (x : Site) :
    visits (H.trace n) x ≤ visits (H.trace m) x := visits_le_prefix (H.prefix_mono h) x

theorem fair_iff_cofinal (H : History b) : H.Fair ↔ H.Cofinal := by
  constructor
  · intro hf w hw
    induction hw with
    | nil => exact ⟨0, by simp⟩
    | @snoc w x hw he ih =>
      obtain ⟨n, hn⟩ := ih
      have later : ∃ m, n ≤ m ∧ visits w x < visits (H.trace m) x := by
        by_cases same : visits w x = visits (H.trace n) x
        · have en := hw.persist (H.legal n) hn same he
          rw [same]
          exact hf n _ (List.prefix_refl _) x en
        · have := hn x
          exact ⟨n, Nat.le_refl _, by omega⟩
      obtain ⟨m, hm, more⟩ := later
      refine ⟨m, ?_⟩
      intro y
      rw [visits_snoc]
      split
      · subst y; exact more
      · exact Nat.le_trans (hn y) (H.visits_mono hm y)
  · intro hc n w hp x he
    obtain ⟨m, h⟩ := hc _ (((H.legal n).of_prefix hp).snoc he)
    refine ⟨max m n, Nat.le_max_right _ _, ?_⟩
    have hx := Nat.le_trans (h x) (H.visits_mono (Nat.le_max_left m n) x)
    rwa [visits_snoc, ite_eq_left rfl] at hx

theorem thresholds (H : History b) (hf : H.Fair) (xs : List Site) (k : Field) :
    (∃ n, ∀ x ∈ xs, k x ≤ visits (H.trace n) x) ↔
    (∃ t, ∀ x ∈ xs, k x ≤ count b t x) := by
  rw [← words_iff_count]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨_, H.legal n, hn⟩
  · rintro ⟨w, hw, h⟩
    obtain ⟨n, hn⟩ := H.fair_iff_cofinal.mp hf w hw
    exact ⟨n, fun x hx => Nat.le_trans (h x hx) (hn x)⟩

theorem threshold (H : History b) (hf : H.Fair) (x : Site) (k : Nat) :
    (∃ n, k ≤ visits (H.trace n) x) ↔ ∃ t, k ≤ count b t x := by
  simpa using H.thresholds hf [x] (fun _ => k)

theorem infiniteAt_iff (H : History b) (hf : H.Fair) (x : Site) :
    (∀ k : Nat, ∃ n, k ≤ visits (H.trace n) x) ↔ InfiniteAt b x :=
  forall_congr' (H.threshold hf x)

theorem explodes_iff (H : History b) (hf : H.Fair) :
    (∀ x, ∀ k : Nat, ∃ n, k ≤ visits (H.trace n) x) ↔ Explodes b :=
  forall_congr' (H.infiniteAt_iff hf)

end History

/-- One finite sweep, reading the inspection list from the tail. -/
def sweep (b : Field) (w : List Site) : List Site → List Site
  | [] => w
  | x :: xs =>
    let v := sweep b w xs
    if 4 ≤ chips b v x then v ++ [x] else v

theorem sweep_spec (b : Field) (w xs : List Site) (hw : Legal b w) :
    List.IsPrefix w (sweep b w xs) ∧ Legal b (sweep b w xs) ∧
      ∀ x ∈ xs, 4 ≤ chips b w x → visits w x < visits (sweep b w xs) x := by
  induction xs with
  | nil => exact ⟨List.prefix_refl _, hw, by simp⟩
  | cons x xs ih =>
    obtain ⟨hp, hv, hl⟩ := ih
    have ge := visits_le_prefix hp
    simp only [sweep]
    split
    · rename_i h
      refine ⟨hp.trans (List.prefix_append _ _), hv.snoc h, ?_⟩
      intro y hy he
      rcases List.mem_cons.mp hy with rfl | hy
      · rw [visits_snoc, ite_eq_left rfl]
        exact Nat.lt_succ_of_le (ge _)
      · exact Nat.lt_of_lt_of_le (hl y hy he) (visits_le_snoc _ _ _)
    · rename_i h
      refine ⟨hp, hv, ?_⟩
      intro y hy he
      rcases List.mem_cons.mp hy with rfl | hy
      · apply Nat.lt_of_le_of_ne (ge _)
        intro same
        exact h (hw.persist hv ge same he)
      · exact hl y hy he

private def segment (n : Nat) : List Int :=
  (List.range (n+1)).flatMap fun (i : Nat) => [(i : Int), -(i : Int)]

private theorem mem_segment (i : Int) (n : Nat) (h : i.natAbs ≤ n) : i ∈ segment n := by
  apply List.mem_flatMap.mpr
  refine ⟨i.natAbs, List.mem_range.mpr (by omega), ?_⟩
  simp only [List.mem_cons]
  omega

def scanSquare (n : Nat) : List Site :=
  (segment n).flatMap fun i => (segment n).map fun j => (i, j)

theorem mem_scanSquare (x : Site) (n : Nat) (h : x.1.natAbs ≤ n) (g : x.2.natAbs ≤ n) :
    x ∈ scanSquare n :=
  List.mem_flatMap.mpr ⟨_, mem_segment _ _ h, List.mem_map.mpr ⟨_, mem_segment _ _ g, rfl⟩⟩

/-- Explicit schedule. Repeated inspections, including the duplicate zero in
the segment enumeration, are allowed and individually tested. -/
def sweeps (b : Field) : Nat → List Site
  | 0 => []
  | t+1 => sweep b (sweeps b t) (scanSquare t)

theorem sweeps_legal (b : Field) (n : Nat) : Legal b (sweeps b n) := by
  induction n with
  | zero => exact .nil
  | succ n ih => exact (sweep_spec b _ (scanSquare n) ih).2.1

def squareHistory (b : Field) : History b where
  trace := sweeps b
  start := rfl
  next n := (sweep_spec b _ (scanSquare n) (sweeps_legal b n)).1
  legal := sweeps_legal b

theorem squareHistory_fair (b : Field) : (squareHistory b).Fair := by
  intro n w hp x he
  let m := max n (max x.1.natAbs x.2.natAbs)
  have nm : n ≤ m := Nat.le_max_left _ _
  have cover : x ∈ scanSquare m := mem_scanSquare x m (by unfold m; omega) (by unfold m; omega)
  have ext := hp.trans ((squareHistory b).prefix_mono nm)
  have ge : ∀ y, visits w y ≤ visits (sweeps b m) y := visits_le_prefix ext
  have hw := ((squareHistory b).legal n).of_prefix hp
  by_cases eq : visits w x = visits (sweeps b m) x
  · have en := hw.persist (sweeps_legal b m) ge eq he
    refine ⟨m+1, by omega, ?_⟩
    rw [eq]
    exact (sweep_spec b _ _ (sweeps_legal b m)).2.2 x cover en
  · exact ⟨m, nm, Nat.lt_of_le_of_ne (ge x) eq⟩

/-- Order independence for finite simultaneous observations along fair runs. -/
theorem fair_histories_agree {b : Field} {H G : History b} (hh : H.Fair) (hg : G.Fair)
    (xs : List Site) (k : Field) :
    (∃ n, ∀ x ∈ xs, k x ≤ visits (H.trace n) x) ↔
    (∃ m, ∀ x ∈ xs, k x ≤ visits (G.trace m) x) :=
  (H.thresholds hh xs k).trans (G.thresholds hg xs k).symm

theorem explodes_iff_every_fair_history (b : Field) :
    Explodes b ↔ ∀ H : History b, H.Fair → ∀ x, ∀ k : Nat, ∃ n, k ≤ visits (H.trace n) x := by
  constructor
  · exact fun h H hf => (H.explodes_iff hf).mpr h
  · exact fun h => ((squareHistory b).explodes_iff (squareHistory_fair b)).mp
      (h _ (squareHistory_fair b))

/-- In the nonexplosive case each finite observation window eventually has its
final sitewise counts and its final chip configuration. The time need not be
uniform over the infinite lattice. -/
theorem Odometer.eventually_on {b u : Field} (hu : Odometer b u)
    {H : History b} (hf : H.Fair) (xs : List Site) :
    ∃ n, ∀ m, n ≤ m → ∀ x ∈ xs, visits (H.trace m) x = u x ∧
      chips b (H.trace m) x ≤ 3 ∧
      chips b (H.trace m) x + 4 * u x = b x + incoming u x := by
  have attain (ys : List Site) :
      ∃ n, ∀ m, n ≤ m → ∀ y ∈ ys, visits (H.trace m) y = u y := by
    induction ys with
    | nil => exact ⟨0, by simp⟩
    | cons y ys ih =>
      obtain ⟨t, ht⟩ := hu.2 y
      obtain ⟨k, hk⟩ := (H.threshold hf y (u y)).mpr ⟨t, Nat.le_of_eq ht.symm⟩
      obtain ⟨n, hn⟩ := ih
      refine ⟨max k n, ?_⟩
      intro m hm x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Nat.le_antisymm
          (Nat.le_trans ((H.legal m).le_count_length _) (least_action hu.1 _ _))
          (Nat.le_trans hk (H.visits_mono (by omega) _))
      · exact hn m (by omega) x hx
  obtain ⟨n, hn⟩ := attain (dependencies xs)
  refine ⟨n, ?_⟩
  intro m hm x hx
  have eq (y : Site) (hy : y ∈ [x, E x, W x, N x, S x]) :
      visits (H.trace m) y = u y := hn m hm y (List.mem_flatMap.mpr ⟨x, hx, hy⟩)
  have here := eq x (by simp)
  have nbrs : incoming (visits (H.trace m)) x = incoming u x := by
    unfold incoming
    rw [eq (E x) (by simp), eq (W x) (by simp), eq (N x) (by simp), eq (S x) (by simp)]
  have bal := (H.legal m).balance x
  rw [here, nbrs] at bal
  have stable := hu.1 x
  exact ⟨here, by omega, bal⟩

theorem fair_history_dichotomy {b : Field} {H : History b} (hf : H.Fair) :
    (∀ x, ∀ k : Nat, ∃ n, k ≤ visits (H.trace n) x) ∨
      ((∀ x, ∃ t, ∀ n, t ≤ n → visits (H.trace n) x = visits (H.trace t) x ∧
        chips b (H.trace n) x = chips b (H.trace t) x ∧ chips b (H.trace n) x ≤ 3) ∧
        ∃ x, ∀ n, visits (H.trace n) x = 0) := by
  by_cases ex : Explodes b
  · exact Or.inl ((H.explodes_iff hf).mpr ex)
  obtain ⟨u, hu⟩ := odometer_of_not_explodes ex
  obtain ⟨z, hz⟩ := hu.has_zero
  refine Or.inr ⟨?_, z, ?_⟩
  · intro x
    obtain ⟨t, ht⟩ := hu.eventually_on hf [x]
    refine ⟨t, ?_⟩
    intro n hn
    obtain ⟨v₁, _, b₁⟩ := ht t (Nat.le_refl _) x (by simp)
    obtain ⟨v₂, s, b₂⟩ := ht n hn x (by simp)
    exact ⟨v₂.trans v₁.symm, by omega, s⟩
  · intro n
    have := Nat.le_trans ((H.legal n).le_count_length z) (least_action hu.1 _ _)
    omega

end Arena
