import Arena.Envelope

/-! A finite min/max game with a public offer followed by a response.
A row may allow the empty offer. We work with integer weights and erase a
one-unit slack by a common cut in the residues of the potentials. -/
namespace Arena.Alt

structure Game (I E : Type) where
  states : List I
  edges : List E
  state_mem : ∀ i, i ∈ states
  edge_mem : ∀ e, e ∈ edges
  next : I → E → I
  good : I → (E → Prop) → Prop
  mono : ∀ i s t, good i s → (∀ e, s e → t e) → good i t
  total : ∀ i, good i (fun _ => True)

variable {I E : Type}

theorem finiteBound (l : List I) (f : I → Nat) : ∃ n : Nat, ∀ i ∈ l, f i ≤ n := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons i l ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨max (f i) n, ?_⟩
    intro j h
    rcases List.mem_cons.mp h with rfl | hj
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (hn _ hj) (Nat.le_max_right _ _)

theorem eventuallyAll (l : List I) (p : I → Nat → Prop)
    (h : ∀ i, ∃ t, ∀ n, t ≤ n → p i n) :
    ∃ t, ∀ n, t ≤ n → ∀ i ∈ l, p i n := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons i l ih =>
    obtain ⟨t, ht⟩ := h i
    obtain ⟨s, hs⟩ := ih
    refine ⟨max t s, ?_⟩
    intro n hn j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact ht n (by omega)
    · exact hs n (by omega) j hj

/-- All afforded edges have nonpositive reduced cost, and stay in X. -/
def Game.slow (g : Game I E) (X : I → Prop) (a : I → E → Int) (p : I → Int) :=
  ∀ i, X i → g.good i (fun e => X (g.next i e) ∧ a i e + p (g.next i e) ≤ p i)

/-- The walker has a legal internal reply of strictly positive reduced cost
to every admissible offer, including offers with edges outside Y. -/
def Game.fast (g : Game I E) (Y : I → Prop) (a : I → E → Int) (K : Int) (p : I → Int) :=
  ∀ i, Y i → ∀ s, g.good i s →
    ∃ e, s e ∧ Y (g.next i e) ∧ p i < K * a i e + p (g.next i e)

def Game.scale (g : Game I E) : Nat := g.states.length + 1

variable (g : Game I E) (a : I → E → Int)

private def Game.affords (v : I → Nat) (i : I) (n : Nat) : Prop :=
  g.good i (fun e => (g.scale : Int) * a i e + (v (g.next i e) : Int) ≤ n + 1)

private theorem Game.advance_exists (v : I → Nat) (i : I) :
    ∃ n, g.affords a v i n ∧ ∀ m, g.affords a v i m → n ≤ m := by
  obtain ⟨n, hn⟩ := finiteBound g.edges
    (fun e => ((g.scale : Int) * a i e + (v (g.next i e) : Int)).toNat)
  have he : g.affords a v i n := by
    refine g.mono _ _ _ (g.total i) ?_
    intro e _
    have := hn _ (g.edge_mem e)
    omega
  exact min_at (g.affords a v i) id n he

private noncomputable def Game.advance (v : I → Nat) (i : I) :=
  Classical.choose (g.advance_exists a v i)

private theorem Game.advance_spec (v : I → Nat) (i : I) :
    g.affords a v i (g.advance a v i) ∧
      ∀ m, g.affords a v i m → g.advance a v i ≤ m :=
  Classical.choose_spec (g.advance_exists a v i)

private noncomputable def Game.value : Nat → I → Nat
  | 0 => fun _ => 0
  | n+1 => g.advance a (Game.value n)

private theorem Game.value_succ (n : Nat) (i : I) :
    g.value a n i ≤ g.value a (n+1) i := by
  induction n generalizing i with
  | zero => simp [value]
  | succ n ih =>
    rw [value, value]
    apply (g.advance_spec a _ i).2
    refine g.mono _ _ _ (g.advance_spec a (g.value a (n+1)) i).1 ?_
    intro e he
    have := ih (g.next i e)
    omega

private theorem Game.value_mono {n t : Nat} (h : n ≤ t) (i : I) :
    g.value a n i ≤ g.value a t i := by
  induction h with
  | refl => exact Nat.le_refl _
  | step h ih => exact Nat.le_trans ih (g.value_succ a _ _)

private def Game.bounded (i : I) : Prop := ∃ k, ∀ n, g.value a n i ≤ k

private theorem Game.eventually_stable {i : I} (h : g.bounded a i) :
    ∃ t, ∀ n, t ≤ n → g.value a n i = g.value a t i := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨t, _, low⟩ := min_at (fun _ : Nat => True) (fun n => k - g.value a n i) 0 trivial
  refine ⟨t, ?_⟩
  intro n hn
  have := low n trivial
  have := g.value_mono a hn i
  have := hk n
  omega

private theorem Game.eventually_exceeds {i : I} (h : ¬g.bounded a i) (k : Int) :
    ∃ t, ∀ n, t ≤ n → k < (g.value a n i : Int) := by
  have hx : ∃ m, k.toNat < g.value a m i := by
    apply Classical.byContradiction
    intro no
    exact h ⟨k.toNat, fun n => Nat.le_of_not_gt (fun z => no ⟨n,z⟩)⟩
  obtain ⟨m, hm⟩ := hx
  refine ⟨m, ?_⟩
  intro n hn
  have := g.value_mono a hn i
  omega

private def Game.crossIneq (n : Nat) (i : I) (e : E) : Prop :=
  let j := g.next i e
  let c := (g.scale : Int) * a i e + (g.value a n j : Int)
  (g.bounded a i → ¬g.bounded a j → (g.value a n i : Int) + 1 < c) ∧
  (¬g.bounded a i → g.bounded a j → c ≤ (g.value a n i : Int))

private theorem Game.cross_eventually (i : I) (e : E) :
    ∃ t, ∀ n, t ≤ n → g.crossIneq a n i e := by
  let j := g.next i e
  let w := (g.scale : Int) * a i e
  by_cases hi : g.bounded a i
  · by_cases hj : g.bounded a j
    · exact ⟨0, fun _ _ => ⟨fun _ h => False.elim (h hj), fun h => False.elim (h hi)⟩⟩
    obtain ⟨k, hk⟩ := hi
    obtain ⟨t, ht⟩ := g.eventually_exceeds a hj ((k : Int)+1-w)
    refine ⟨t, fun n hn => ⟨fun _ _ => ?_, fun h => False.elim (h ⟨k,hk⟩)⟩⟩
    have := ht n hn
    have := hk n
    change (g.value a n i : Int) + 1 < w + (g.value a n j : Int)
    omega
  by_cases hj : g.bounded a j
  · obtain ⟨k, hk⟩ := hj
    obtain ⟨t, ht⟩ := g.eventually_exceeds a hi (w+k)
    refine ⟨t, fun n hn => ⟨fun h => False.elim (hi h), fun _ _ => ?_⟩⟩
    have := ht n hn
    have := hk n
    change w + (g.value a n j : Int) ≤ (g.value a n i : Int)
    omega
  exact ⟨0, fun _ _ => ⟨fun h => False.elim (hi h), fun _ h => False.elim (hj h)⟩⟩

private def Game.localIneq (i : I) (n : Nat) : Prop :=
  (g.bounded a i → g.value a (n+1) i = g.value a n i) ∧
  (¬g.bounded a i → 0 < g.value a n i) ∧ ∀ e, g.crossIneq a n i e

private theorem Game.local_eventually (i : I) :
    ∃ t, ∀ n, t ≤ n → g.localIneq a i n := by
  obtain ⟨s, hs⟩ := eventuallyAll g.edges (fun e n => g.crossIneq a n i e) (g.cross_eventually a i)
  by_cases hi : g.bounded a i
  · obtain ⟨t, ht⟩ := g.eventually_stable a hi
    refine ⟨max s t, fun n hn => ⟨fun _ => ?_, fun h => False.elim (h hi),
      fun e => hs n (by omega) e (g.edge_mem e)⟩⟩
    rw [ht (n+1) (by omega), ht n (by omega)]
  obtain ⟨t, ht⟩ := g.eventually_exceeds a hi 0
  refine ⟨max s t, fun n hn => ⟨fun h => False.elim (hi h), fun _ => ?_,
    fun e => hs n (by omega) e (g.edge_mem e)⟩⟩
  have := ht n (by omega)
  omega

end Arena.Alt

namespace Arena.Alt

variable {I E : Type}

private def qround (K k v : Nat) := v/K + if v%K < k then 0 else 1

private theorem qround_bounds {K k v : Nat} (hK : 0 < K) (hk : k < K) (gap : v%K ≠ k) :
    K * qround K k v + k < v + K ∧ v < K * qround K k v + k := by
  have := Nat.mod_add_div v K
  have := Nat.mod_lt v hK
  unfold qround
  split <;> simp only [Nat.mul_add, Nat.mul_zero, Nat.mul_one] <;> omega

private theorem qround_step {K k v u : Nat} {d : Int} (hK : 0 < K) (hk : k < K)
    (fv : v%K ≠ k) (fu : u%K ≠ k) (step : (K : Int)*d + u ≤ v + 1) :
    d + ↑(qround K k u) ≤ (qround K k v : Int) := by
  have hlo := (qround_bounds hK hk fu).1
  have hhi := (qround_bounds hK hk fv).2
  have lt : (K : Int)*(d + ↑(qround K k u)) < K * ((qround K k v : Int)+1) := by
    rw [Int.mul_add, Int.mul_add, Int.mul_one, ← Int.natCast_mul, ← Int.natCast_mul]
    omega
  have := Int.lt_of_mul_lt_mul_left lt (show (0:Int) ≤ K by omega)
  omega

variable (g : Game I E) (a : I → E → Int)

private theorem Game.gap (v : I → Nat) : ∃ k : Nat, k < g.scale ∧ ∀ i, v i % g.scale ≠ k := by
  apply Classical.byContradiction
  intro no
  have cover : List.range g.scale ⊆ g.states.map (fun i => v i % g.scale) := by
    intro k hk
    have hit : ∃ i, v i % g.scale = k := by
      apply Classical.byContradiction
      intro nh
      exact no ⟨k, List.mem_range.mp hk, fun i e => nh ⟨i,e⟩⟩
    obtain ⟨i, hi⟩ := hit
    exact List.mem_map.mpr ⟨i, g.state_mem _, hi⟩
  have := List.Nodup.length_le_of_subset List.nodup_range cover
  simp [scale] at this
  omega

/-- Scalar alternative with both sides of the partition certified on their
entire induced regions. A possibly empty bounded region is handled without
dividing by its cardinality. -/
theorem Game.scalar :
    ∃ (X : I → Prop) (p v : I → Int),
      g.slow X a p ∧ g.fast (fun i => ¬ X i) a g.scale v := by
  obtain ⟨t, ht⟩ := eventuallyAll g.states (g.localIneq a) (g.local_eventually a)
  have he (i : I) := ht t (Nat.le_refl _) i (g.state_mem i)
  let v := g.value a t
  obtain ⟨k, hk, gap⟩ := g.gap v
  have hK : 0 < g.scale := Nat.succ_pos _
  refine ⟨g.bounded a, fun i => ↑(qround g.scale k (v i)), fun i => ↑(v i), ?_, ?_⟩
  · intro i hi
    have ok : g.affords a v i (v i) := by
      have h := (g.advance_spec a v i).1
      have eq := (he i).1 hi
      rw [Game.value] at eq
      change g.advance a v i = v i at eq
      rw [eq] at h
      exact h
    refine g.mono _ _ _ ok ?_
    intro e edge
    have hj : g.bounded a (g.next i e) := by
      apply Classical.byContradiction
      intro no
      exact Int.lt_irrefl _ (Int.lt_of_lt_of_le (((he i).2.2 e).1 hi no) edge)
    exact ⟨hj, qround_step hK hk (gap i) (gap _) edge⟩
  intro i hi s hs
  have pos : 0 < v i := (he i).2.1 hi
  have need : ∃ e, s e ∧ (v i : Int) < (g.scale : Int) * a i e + v (g.next i e) := by
    apply Classical.byContradiction
    intro no
    have ok : g.affords a v i (v i-1) := by
      refine g.mono _ _ _ hs ?_
      intro e edge
      have le := Int.le_of_not_gt (fun z => no ⟨e,edge,z⟩)
      omega
    have hi' : v i ≤ g.advance a v i := g.value_succ a t i
    have := (g.advance_spec a v i).2 _ ok
    omega
  obtain ⟨e,hs',hne⟩ := need
  exact ⟨e, hs', fun hj => Int.lt_irrefl _ (Int.lt_of_lt_of_le hne (((he i).2.2 e).2 hi hj)), hne⟩

end Arena.Alt
