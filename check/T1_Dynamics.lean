import Arena.Questions

/-!
AUDIT FILE 1.  Imports the statement file only (not the proof library).
Everything here is proved from the definitions in Arena/Questions.lean.

* the recurrence never truncates and is the mass balance of the parallel rule;
* the limiting count exists exactly when `finiteAt` holds;
* `finiteAt` is non-trivial: explicit finite and explicit exploding inputs,
  stable and unstable, including the row example of the problem text.
-/
open Arena.Questions
namespace Audit

theorem fires_cases (h : Grid) (x : Point) :
    (4 ≤ h x ∧ fires h x = 1) ∨ (h x < 4 ∧ fires h x = 0) := by
  unfold fires; split <;> omega

/-- The natural subtraction in `after` is exact. -/
theorem after_exact (h : Grid) (x : Point) :
    after h x + 4 * fires h x =
      h x + (fires h (x.1+1,x.2) + fires h (x.1-1,x.2) + fires h (x.1,x.2+1) + fires h (x.1,x.2-1)) := by
  have := fires_cases h x
  unfold after
  omega

theorem rounds_succ (H : Grid) (t : Nat) :
    rounds H (t+1) = (after (rounds H t).1, fun x => (rounds H t).2 x + fires (rounds H t).1 x) := rfl

/-- Conservation of grains, at every time and site and for every initial pile. -/
theorem mass (H : Grid) (t : Nat) (x : Point) :
    (rounds H t).1 x + 4 * (rounds H t).2 x =
      H x + ((rounds H t).2 (x.1+1,x.2) + (rounds H t).2 (x.1-1,x.2)
        + (rounds H t).2 (x.1,x.2+1) + (rounds H t).2 (x.1,x.2-1)) := by
  induction t with
  | zero => simp [rounds]
  | succ t ih =>
    have e := after_exact (rounds H t).1 x
    simp only [rounds_succ]
    omega

theorem mono_succ (H : Grid) (t : Nat) (x : Point) : (rounds H t).2 x ≤ (rounds H (t+1)).2 x := by
  simp only [rounds_succ]; omega

theorem mono (H : Grid) {s t : Nat} (h : s ≤ t) (x : Point) : (rounds H s).2 x ≤ (rounds H t).2 x := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (mono_succ H _ x)

/-- `n` is the limiting number of firings at `x`. -/
def LimitIs (H : Grid) (x : Point) (n : Nat) : Prop := ∃ T, ∀ t, T ≤ t → (rounds H t).2 x = n

/-- `finiteAt` says precisely that the limiting number of firings is a natural number. -/
theorem finiteAt_iff_limit (H : Grid) (x : Point) : finiteAt H x ↔ ∃ n, LimitIs H x n := by
  constructor
  · rintro ⟨B,hB⟩
    induction B with
    | zero => exact ⟨0,0,fun t _ => Nat.le_zero.mp (hB t)⟩
    | succ B ih =>
      by_cases h : ∃ T, (rounds H T).2 x = B+1
      · obtain ⟨T,hT⟩ := h
        exact ⟨B+1,T,fun t ht => Nat.le_antisymm (hB t) (hT ▸ mono H ht x)⟩
      · refine ih (fun t => ?_)
        have a := hB t
        have b : (rounds H t).2 x ≠ B+1 := fun e => h ⟨t,e⟩
        omega
  · rintro ⟨n,T,hT⟩
    refine ⟨n,fun t => ?_⟩
    have a := mono H (Nat.le_max_left t T) x
    rw [hT _ (Nat.le_max_right t T)] at a
    exact a

/-- `infiniteAt` is the exact negation. -/
theorem infiniteAt_iff_not (H : Grid) (x : Point) : infiniteAt H x ↔ ¬ finiteAt H x := by
  constructor
  · rintro h ⟨B,hB⟩
    obtain ⟨t,ht⟩ := h (B+1) (by omega)
    have := hB t
    omega
  · intro h k _
    apply Classical.byContradiction
    intro hn
    refine h ⟨k,fun t => ?_⟩
    have : ¬ k ≤ (rounds H t).2 x := fun e => hn ⟨t,e⟩
    omega

/-- Least action, re-proved here from the recurrence of the question file. -/
theorem least (H F : Grid)
    (hF : ∀ x : Point, H x + (F (x.1+1,x.2) + F (x.1-1,x.2) + F (x.1,x.2+1) + F (x.1,x.2-1)) ≤ 4 * F x + 3)
    (t : Nat) (x : Point) : (rounds H t).2 x ≤ F x := by
  induction t generalizing x with
  | zero => exact Nat.zero_le _
  | succ t ih =>
    have m := mass H t x
    have f := hF x
    have c := fires_cases (rounds H t).1 x
    have h0 := ih x
    have h1 := ih (x.1+1,x.2)
    have h2 := ih (x.1-1,x.2)
    have h3 := ih (x.1,x.2+1)
    have h4 := ih (x.1,x.2-1)
    simp only [rounds_succ]
    omega

theorem tiled_one (n : Nat) (x : Point) : tiled (1,1,[[n]]) x = n := by
  simp [tiled, Int.emod_one]

/-! ### Finite instances -/

/-- Constant height three, empty list: nothing ever fires. -/
theorem threes_alone : finiteAt (initial ((1,1,[[3]]),[])) (0,0) :=
  ⟨0,fun t => least _ (fun _ => 0) (fun x => by simp [initial,tiled_one]) t _⟩

/-- An initially UNSTABLE table with finite counts: rows of height 5 and 1. -/
theorem unstable_but_finite : finiteAt (initial ((1,2,[[5,1]]),[])) (0,0) := by
  refine ⟨1,fun t => Nat.le_trans (least _ (fun x => if x.2 % 2 = 0 then 1 else 0) (fun x => ?_) t _) (by simp)⟩
  have two : x.2 % 2 = 0 ∨ x.2 % 2 = 1 := by omega
  rcases two with e | e
  · have a : (x.2+1) % 2 ≠ 0 := by omega
    have b : (x.2-1) % 2 ≠ 0 := by omega
    simp [initial,tiled,Int.emod_one,e,a,b]
  · have a : (x.2+1) % 2 = 0 := by omega
    have b : (x.2-1) % 2 = 0 := by omega
    simp [initial,tiled,Int.emod_one,e,a,b]

/-- The example in the problem text: every fourth row at height three, the
other rows empty, one grain added at the origin. -/
def rowInput : Request := ((1,4,[[3,0,0,0]]),[((0,0),1)])

theorem row_table (x : Point) : tiled (1,4,[[3,0,0,0]]) x = if x.2 % 4 = 0 then 3 else 0 := by
  have four : x.2 % 4 = 0 ∨ x.2 % 4 = 1 ∨ x.2 % 4 = 2 ∨ x.2 % 4 = 3 := by omega
  rcases four with e | e | e | e <;> simp [tiled,Int.emod_one,e]

theorem row_upper (t : Nat) (x : Point) :
    (rounds (initial rowInput) t).2 x ≤ if x.2 = 0 then 1 else 0 := by
  refine least _ (fun x => if x.2 = 0 then 1 else 0) (fun x => ?_) t x
  obtain ⟨i,j⟩ := x
  have hs : (if ((i,j) : Point) = (0,0) then 1 else 0) ≤ 1 := by split <;> omega
  simp only [initial,rowInput,row_table,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  by_cases a : j = 0
  · subst j; simp; split <;> omega
  · have ne : ((i,j) : Point) ≠ (0,0) := fun e => a (congrArg Prod.snd e)
    simp only [ite_eq_right a, ite_eq_right ne]
    by_cases b : j + 1 = 0
    · have : j % 4 ≠ 0 := by omega
      have c : ¬ j - 1 = 0 := by omega
      simp [b,c,this]
    · by_cases c : j - 1 = 0
      · have : j % 4 ≠ 0 := by omega
        simp [b,c,this]
      · simp only [ite_eq_right b, ite_eq_right c]; split <;> omega

theorem row_lower (n : Nat) : ∀ i : Int, i.natAbs = n → 1 ≤ (rounds (initial rowInput) (n+1)).2 (i,0) := by
  induction n with
  | zero =>
    intro i hi
    have : i = 0 := by omega
    subst i
    decide
  | succ n ih =>
    intro i hi
    have up := mono_succ (initial rowInput) (n+1) (i,0)
    have m := mass (initial rowInput) (n+1) (i,0)
    have c := fires_cases (rounds (initial rowInput) (n+1)).1 (i,0)
    have h3 : 3 ≤ initial rowInput (i,0) := by
      simp only [initial,rowInput,row_table]; simp
    have nb : 1 ≤ (rounds (initial rowInput) (n+1)).2 (i+1,0) + (rounds (initial rowInput) (n+1)).2 (i-1,0) := by
      by_cases s : 0 < i
      · have := ih (i-1) (by omega); omega
      · have := ih (i+1) (by omega); omega
    simp only [rounds_succ _ (n+1)] at up ⊢
    simp only at m
    omega

/-- Whole row fires exactly once each; no other site ever fires.  Hence
infinitely many distinct sites fire, and the required answer is "finite". -/
theorem row_exact (x : Point) :
    LimitIs (initial rowInput) x (if x.2 = 0 then 1 else 0) := by
  obtain ⟨i,j⟩ := x
  by_cases h : j = 0
  · subst j
    refine ⟨i.natAbs+1,fun t ht => ?_⟩
    have lo := Nat.le_trans (row_lower i.natAbs i rfl) (mono _ ht (i,0))
    have hi := row_upper t (i,0)
    simp only [ite_true] at hi ⊢
    omega
  · refine ⟨0,fun t _ => ?_⟩
    have hi := row_upper t (i,j)
    simp only [ite_eq_right h] at hi ⊢
    omega

theorem row_finite : finiteAt (initial rowInput) (0,0) :=
  (finiteAt_iff_limit _ _).mpr ⟨_,row_exact _⟩

/-! ### Exploding instances -/

/-- Constant height four, empty list: every site fires in every round. -/
theorem fours (t : Nat) (x : Point) :
    (rounds (initial ((1,1,[[4]]),[])) t).1 x = 4 ∧ (rounds (initial ((1,1,[[4]]),[])) t).2 x = t := by
  induction t generalizing x with
  | zero => simp [rounds,initial,tiled_one]
  | succ t ih =>
    have f (y : Point) : fires (rounds (initial ((1,1,[[4]]),[])) t).1 y = 1 := by
      unfold fires; rw [(ih y).1]; rfl
    refine ⟨?_,?_⟩
    · simp only [rounds_succ,after,f,(ih x).1]
    · simp only [rounds_succ,f,(ih x).2]

theorem fours_explode (x : Point) : infiniteAt (initial ((1,1,[[4]]),[])) x :=
  fun k _ => ⟨k,Nat.le_of_eq (fours k x).2.symm⟩

/-- One grain on constant height three (a STABLE background). -/
def spark : Request := ((1,1,[[3]]),[((0,0),1)])

theorem spark_at (x : Point) : initial spark x = 3 + if x = (0,0) then 1 else 0 := by
  simp [initial,spark,tiled_one]

private theorem walk (P : Point → Prop) (h0 : P (0,0))
    (h : ∀ x, P x → P (x.1+1,x.2) ∧ P (x.1-1,x.2) ∧ P (x.1,x.2+1) ∧ P (x.1,x.2-1)) (x : Point) : P x := by
  have row : ∀ n : Nat, ∀ i : Int, i.natAbs = n → P (i,0) := by
    intro n
    induction n with
    | zero => intro i hi; have : i = 0 := by omega
              subst i; exact h0
    | succ n ih =>
      intro i hi
      by_cases s : 0 < i
      · have := (h _ (ih (i-1) (by omega))).1
        simpa using this
      · have := (h _ (ih (i+1) (by omega))).2.1
        simpa using this
  have col : ∀ n : Nat, ∀ i j : Int, j.natAbs = n → P (i,j) := by
    intro n
    induction n with
    | zero => intro i j hj; have : j = 0 := by omega
              subst j; exact row _ i rfl
    | succ n ih =>
      intro i j hj
      by_cases s : 0 < j
      · have := (h _ (ih i (j-1) (by omega))).2.2.1
        simpa using this
      · have := (h _ (ih i (j+1) (by omega))).2.2.2
        simpa using this
  exact col _ x.1 x.2 rfl

/-- If all sites reach `k` firings then all reach `k+1`. -/
theorem spark_next (k : Nat) (all : ∀ x, ∃ t, k ≤ (rounds (initial spark) t).2 x) (x : Point) :
    ∃ t, k+1 ≤ (rounds (initial spark) t).2 x := by
  -- a common time for a site and its four neighbours
  have star (y : Point) : ∃ T, ∀ t, T ≤ t → k ≤ (rounds (initial spark) t).2 y ∧
      k ≤ (rounds (initial spark) t).2 (y.1+1,y.2) ∧ k ≤ (rounds (initial spark) t).2 (y.1-1,y.2) ∧
      k ≤ (rounds (initial spark) t).2 (y.1,y.2+1) ∧ k ≤ (rounds (initial spark) t).2 (y.1,y.2-1) := by
    obtain ⟨a,ha⟩ := all y
    obtain ⟨b,hb⟩ := all (y.1+1,y.2)
    obtain ⟨c,hc⟩ := all (y.1-1,y.2)
    obtain ⟨d,hd⟩ := all (y.1,y.2+1)
    obtain ⟨e,he⟩ := all (y.1,y.2-1)
    refine ⟨a+b+c+d+e,fun t ht => ⟨?_,?_,?_,?_,?_⟩⟩
    · exact Nat.le_trans ha (mono _ (by omega) _)
    · exact Nat.le_trans hb (mono _ (by omega) _)
    · exact Nat.le_trans hc (mono _ (by omega) _)
    · exact Nat.le_trans hd (mono _ (by omega) _)
    · exact Nat.le_trans he (mono _ (by omega) _)
  -- one more grain than the neighbours can absorb forces one more firing
  have push (y : Point) (T : Nat) (hT : k ≤ (rounds (initial spark) T).2 y)
      (extra : 4*k + 4 ≤ initial spark y + ((rounds (initial spark) T).2 (y.1+1,y.2)
        + (rounds (initial spark) T).2 (y.1-1,y.2) + (rounds (initial spark) T).2 (y.1,y.2+1)
        + (rounds (initial spark) T).2 (y.1,y.2-1))) :
      k+1 ≤ (rounds (initial spark) (T+1)).2 y := by
    have m := mass (initial spark) T y
    have c := fires_cases (rounds (initial spark) T).1 y
    simp only [rounds_succ]
    omega
  refine walk (fun x => ∃ t, k+1 ≤ (rounds (initial spark) t).2 x) ?_ ?_ x
  · obtain ⟨T,hT⟩ := star (0,0)
    obtain ⟨h0,h1,h2,h3,h4⟩ := hT T (Nat.le_refl _)
    refine ⟨T+1,push (0,0) T h0 ?_⟩
    have := spark_at (0,0)
    simp only [ite_true] at this
    simp only at h1 h2 h3 h4 ⊢
    omega
  · rintro ⟨i,j⟩ ⟨s,hs⟩
    have go (y : Point) (near : (i,j) = (y.1+1,y.2) ∨ (i,j) = (y.1-1,y.2) ∨
        (i,j) = (y.1,y.2+1) ∨ (i,j) = (y.1,y.2-1)) : ∃ t, k+1 ≤ (rounds (initial spark) t).2 y := by
      obtain ⟨T,hT⟩ := star y
      obtain ⟨h0,h1,h2,h3,h4⟩ := hT (T+s) (by omega)
      have more : k+1 ≤ (rounds (initial spark) (T+s)).2 (i,j) := Nat.le_trans hs (mono _ (by omega) _)
      refine ⟨T+s+1,push y (T+s) h0 ?_⟩
      have base : 3 ≤ initial spark y := by rw [spark_at]; omega
      rcases near with e | e | e | e <;> rw [e] at more <;> omega
    refine ⟨go _ ?_,go _ ?_,go _ ?_,go _ ?_⟩ <;> simp

theorem spark_explodes (x : Point) : infiniteAt (initial spark) x := by
  have all : ∀ k, ∀ x, ∃ t, k ≤ (rounds (initial spark) t).2 x := by
    intro k
    induction k with
    | zero => exact fun x => ⟨0,Nat.zero_le _⟩
    | succ k ih => exact spark_next k ih
  exact fun k _ => all k x

/-! ### Both answers occur, even over one fixed stable table -/

theorem both_answers :
    (∃ z : Request, 0 < z.1.1 ∧ 0 < z.1.2.1 ∧ finiteAt (initial z) (0,0)) ∧
    (∃ z : Request, 0 < z.1.1 ∧ 0 < z.1.2.1 ∧ ¬ finiteAt (initial z) (0,0)) :=
  ⟨⟨((1,1,[[3]]),[]),by decide,by decide,threes_alone⟩,
   ⟨spark,by decide,by decide,(infiniteAt_iff_not _ _).mp (spark_explodes _)⟩⟩

#print axioms finiteAt_iff_limit
#print axioms unstable_but_finite
#print axioms row_exact
#print axioms fours_explode
#print axioms spark_explodes
#print axioms both_answers
end Audit
