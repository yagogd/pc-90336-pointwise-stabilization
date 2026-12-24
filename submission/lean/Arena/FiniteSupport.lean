import Arena.FiniteBarrier
import Arena.Lists

/-! Finite support of a stabilizing list on an activated background.
In particular, this support claim is about the activated representative,
not necessarily about the original equivalent table. -/

namespace Arena.Finite

open Arena.Point

variable {b : Field} {F : Region} {xs : List (Site × Nat)} {p q r t : Nat} {x y : Site}

private theorem binary_swap (b : Field) (r t : Nat) (x : Site) :
    binary (reflect b) (fortSquare r) t x = binary b (fortSquare r) t (x.2,x.1) := by
  induction t generalizing x with
  | zero =>
    simp [binary,mem_fortSquare,and_comm]
  | succ t ih =>
    have eq : incoming (binary (reflect b) (fortSquare r) t) x =
        incoming (binary b (fortSquare r) t) (x.2,x.1) := by
      simp only [incoming,ih,E,W,N,S]
      omega
    simp only [binary,ih,eq,reflect]

theorem test_swap (test : testSquare b p q r t = true) :
    testSquare (reflect b) q p r t = true := by
  obtain ⟨pr,qr,h⟩ := (testSquare_spec _ _ _ _ _).mp test
  refine (testSquare_spec _ _ _ _ _).mpr ⟨qr,pr,?_⟩
  intro i hi x hx
  have swap : (i.2,i.1) ∈ fourMoves := by
    simp only [fourMoves,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl <;> decide
  have mem : (x.2,x.1) ∈ fortSquare r :=
    (mem_fortSquare _ _).mpr ((mem_fortSquare _ _).mp hx).symm
  rw [binary_swap]
  exact h _ swap _ mem

theorem fort_swap (hf : Fort b F) : Fort (reflect b) (fun z => F (z.2,z.1)) := by
  obtain ⟨x,hx⟩ := hf.1
  refine ⟨⟨(x.2,x.1),hx⟩,?_⟩
  intro y hy
  have quota := hf.2 (y.2,y.1) hy
  change reflect b y + incoming (reflect (outside F)) y ≤ 3
  simp only [incoming,reflect,E,W,N,S] at quota ⊢
  omega

theorem vertical (hf : Fort b F) (per : Axial b p q) (hp : 0 < p) (hq : 0 < q)
    (test : testSquare b p q r t = true)
    (path : Reach (fun z => ¬ F z = true) x y) :
    y.2 - x.2 ≤ (2*(r+t)+q : Nat) :=
  horizontal (fort_swap hf) per.reflect hq hp (test_swap test) (swapReach path)

/-- Unlike an inradius estimate, this controls arbitrarily thin paths. -/
theorem diameter (hf : Fort b F) (per : Axial b p q) (hp : 0 < p) (hq : 0 < q)
    (test : testSquare b p q r t = true)
    (path : Reach (fun z => ¬ F z = true) x y) :
    (y.1-x.1).natAbs ≤ 2*(r+t)+p ∧ (y.2-x.2).natAbs ≤ 2*(r+t)+q := by
  have := horizontal hf per hp hq test path
  have := horizontal hf per hp hq test path.symm
  have := vertical hf per hp hq test path
  have := vertical hf per hp hq test path.symm
  omega

private theorem positive_neighbour {v : Field} (h : 0 < incoming v x) :
    ∃ z, Adj x z ∧ 0 < v z := by
  unfold incoming at h
  by_cases a : 0 < v (E x)
  · exact ⟨_,.inl rfl,a⟩
  by_cases c : 0 < v (W x)
  · exact ⟨_,.inr (.inl rfl),c⟩
  by_cases d : 0 < v (N x)
  · exact ⟨_,.inr (.inr (.inl rfl)),d⟩
  exact ⟨_,.inr (.inr (.inr rfl)),by omega⟩

/-- The path to a source uses only sites fired by the observation time. -/
theorem to_source (hb : Stable b) (h : 0 < count (deposit b xs) t x) :
    ∃ a ∈ xs, Reach (fun z => 0 < count (deposit b xs) t z) x a.1 := by
  induction t generalizing x with
  | zero => simp [count] at h
  | succ t ih =>
    have liftP (z : Site) (h0 : 0 < count (deposit b xs) t z) :
        0 < count (deposit b xs) (t+1) z := Nat.lt_of_lt_of_le h0 (count_succ_ge _ _ _)
    by_cases old : 0 < count (deposit b xs) t x
    · obtain ⟨a,ha,path⟩ := ih old
      exact ⟨a,ha,path.mono liftP⟩
    by_cases hit : ∃ a ∈ xs, a.1 = x
    · obtain ⟨a,ha,eq⟩ := hit
      exact ⟨a,ha,by rw [eq]; exact .base h⟩
    have low : deposit b xs x ≤ 3 := by
      rw [deposit_outside b xs x (fun a ha e => hit ⟨a,ha,e⟩)]
      exact hb x
    have inc : 0 < incoming (count (deposit b xs) t) x := by
      simp only [count,step,enabled] at h
      split at h <;> omega
    obtain ⟨z,e,hz⟩ := positive_neighbour inc
    obtain ⟨a,ha,path⟩ := ih hz
    refine ⟨a,ha,?_⟩
    exact ((Reach.base (P := fun w => 0 < count (deposit b xs) (t+1) w) (x := x) h).step e
      (liftP z hz)).trans (path.mono liftP)

/-- Explicit coordinate-wise bound for an activated
representative, using only the seed activation certificate. -/
theorem near_source (hb : Stable b) (per : Axial b p q) (hp : 0 < p) (hq : 0 < q)
    (test : testSquare b p q r t = true) (hn : ¬ Explodes (deposit b xs)) {k : Nat}
    (h : 0 < count (deposit b xs) k x) :
    ∃ a ∈ xs, (x.1-a.1.1).natAbs ≤ 2*(r+t)+p ∧ (x.2-a.1.2).natAbs ≤ 2*(r+t)+q := by
  obtain ⟨u,hu⟩ := odometer_of_not_explodes hn
  obtain ⟨z,hz⟩ := hu.has_zero
  have base : Stabilizer b u := stab_mono (deposit_le b xs) hu.1
  have hf := min_fort (z := z) base (fun y => by omega)
  obtain ⟨a,ha,path⟩ := to_source hb h
  refine ⟨a,ha,diameter hf per hp hq test (path.symm.mono ?_)⟩
  intro y hy eq
  have same := of_decide_eq_true eq
  have := least_action hu.1 k y
  omega

def sourceSize (xs : List (Site × Nat)) : Nat := (xs.map (fun a => radius a.1)).sum

theorem source_le {a : Site × Nat} (ha : a ∈ xs) : radius a.1 ≤ sourceSize xs := by
  induction xs with
  | nil => contradiction
  | cons u us ih =>
    simp only [sourceSize,List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp ha with rfl|h
    · omega
    · exact Nat.le_trans (ih h) (Nat.le_add_left _ _)

def supportSize (xs : List (Site × Nat)) (p q r t : Nat) := sourceSize xs + 2*(r+t)+p+q

theorem support_bound (hb : Stable b) (per : Axial b p q) (hp : 0 < p) (hq : 0 < q)
    (test : testSquare b p q r t = true) (hn : ¬ Explodes (deposit b xs)) {k : Nat}
    (h : 0 < count (deposit b xs) k x) :
    x ∈ fortSquare (supportSize xs p q r t) := by
  obtain ⟨a,ha,hx,hy⟩ := near_source hb per hp hq test hn h
  have := source_le ha
  rw [mem_fortSquare]
  unfold supportSize
  unfold radius at this
  omega

end Arena.Finite
