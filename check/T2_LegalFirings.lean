import Arena.Questions

/-!
AUDIT FILE 2.  Imports the statement file only (not the proof library).
Independent definition of finite legal sequences of INDIVIDUAL firings and an
independent proof that the parallel-round count of Questions.lean and the
supremum over such sequences agree, for every initial pile whatsoever
(no periodicity, stability or finiteness of the set of unstable sites).
-/
open Arena.Questions
namespace AuditWords

/-- `y` is one of the four axial neighbours of `x`. -/
def Near (x y : Point) : Prop :=
  y = (x.1+1,x.2) ∨ y = (x.1-1,x.2) ∨ y = (x.1,x.2+1) ∨ y = (x.1,x.2-1)

instance (x y : Point) : Decidable (Near x y) := by unfold Near; infer_instance

/-- One individual firing at `x`: it loses four grains, each axial neighbour gains one. -/
def fireOne (h : Grid) (x : Point) : Grid := fun y =>
  if y = x then h y - 4 else if Near x y then h y + 1 else h y

/-- `Play H w K`: from `H` the sites of `w` fire one at a time in this order, each
having at least four grains at its turn.  `K` is the resulting pile. -/
inductive Play (H : Grid) : List Point → Grid → Prop
  | start : Play H [] H
  | fire {w : List Point} {K : Grid} {x : Point} :
      Play H w K → 4 ≤ K x → Play H (w ++ [x]) (fireOne K x)

/-! Facts on the recurrence (as in file 1). -/

theorem fires_cases (h : Grid) (x : Point) :
    (4 ≤ h x ∧ fires h x = 1) ∨ (h x < 4 ∧ fires h x = 0) := by
  unfold fires; split <;> omega

theorem rounds_succ (H : Grid) (t : Nat) :
    rounds H (t+1) = (after (rounds H t).1, fun x => (rounds H t).2 x + fires (rounds H t).1 x) := rfl

theorem mass (H : Grid) (t : Nat) (x : Point) :
    (rounds H t).1 x + 4 * (rounds H t).2 x =
      H x + ((rounds H t).2 (x.1+1,x.2) + (rounds H t).2 (x.1-1,x.2)
        + (rounds H t).2 (x.1,x.2+1) + (rounds H t).2 (x.1,x.2-1)) := by
  induction t with
  | zero => simp [rounds]
  | succ t ih =>
    have c := fires_cases (rounds H t).1 x
    simp only [rounds_succ, after]
    omega

theorem mono_succ (H : Grid) (t : Nat) (x : Point) : (rounds H t).2 x ≤ (rounds H (t+1)).2 x := by
  simp only [rounds_succ]; omega

/-! Counting in words. -/

def ind (a b : Point) : Nat := if a = b then 1 else 0

theorem count_snoc (w : List Point) (x y : Point) : (w ++ [x]).count y = w.count y + ind x y := by
  rw [List.count_append]
  by_cases h : x = y
  · subst h; simp [ind]
  · simp [ind, h]

theorem near_sum (x y : Point) :
    ind x (y.1+1,y.2) + ind x (y.1-1,y.2) + ind x (y.1,y.2+1) + ind x (y.1,y.2-1) =
      if y = x then 0 else if Near x y then 1 else 0 := by
  obtain ⟨a,b⟩ := x
  obtain ⟨c,d⟩ := y
  simp only [ind, Near, Prod.mk.injEq]
  repeat' split
  all_goals omega

/-- Mass balance along a legal sequence. -/
theorem play_mass {H K : Grid} {w : List Point} (h : Play H w K) (y : Point) :
    K y + 4 * w.count y =
      H y + (w.count (y.1+1,y.2) + w.count (y.1-1,y.2) + w.count (y.1,y.2+1) + w.count (y.1,y.2-1)) := by
  induction h with
  | start => simp
  | @fire w K x _ en ih =>
    simp only [count_snoc]
    have ns := near_sum x y
    by_cases e : y = x
    · subst e
      have self : ind y y = 1 := by simp [ind]
      simp only [fireOne, ite_true] at ns ⊢
      omega
    · have self : ind x y = 0 := by simp [ind, Ne.symm e]
      simp only [fireOne, ite_eq_right e] at ns ⊢
      split <;> simp_all
      omega

/-- A legal sequence of length `n` is dominated by `n` parallel rounds. -/
theorem play_le {H K : Grid} {w : List Point} (h : Play H w K) :
    ∀ y, w.count y ≤ (rounds H w.length).2 y := by
  induction h with
  | start => intro y; simp
  | @fire w K x hw en ih =>
    intro y
    rw [count_snoc, List.length_append, List.length_singleton]
    have up := mono_succ H w.length y
    have a := ih y
    by_cases e : x = y
    · subst e
      have self : ind x x = 1 := by simp [ind]
      have pm := play_mass hw x
      have rm := mass H w.length x
      have c := fires_cases (rounds H w.length).1 x
      have h1 := ih (x.1+1,x.2)
      have h2 := ih (x.1-1,x.2)
      have h3 := ih (x.1,x.2+1)
      have h4 := ih (x.1,x.2-1)
      simp only [rounds_succ] at up ⊢
      omega
    · have self : ind x y = 0 := by simp [ind, e]
      omega

def around (F : List Point) : List Point :=
  F.flatMap fun x => [x,(x.1+1,x.2),(x.1-1,x.2),(x.1,x.2+1),(x.1,x.2-1)]

theorem mem_around {F : List Point} {x y : Point} (hx : x ∈ F)
    (hy : y ∈ [x,(x.1+1,x.2),(x.1-1,x.2),(x.1,x.2+1),(x.1,x.2-1)]) : y ∈ around F :=
  List.mem_flatMap.mpr ⟨x,hx,hy⟩

/-- Conversely the counts after `t` rounds are attained, simultaneously on any
finite set of sites and nowhere exceeded, by one finite legal sequence. -/
theorem play_reach (H : Grid) (t : Nat) (F : List Point) :
    ∃ w K, Play H w K ∧ (∀ y, w.count y ≤ (rounds H t).2 y) ∧ ∀ y ∈ F, w.count y = (rounds H t).2 y := by
  induction t generalizing F with
  | zero => exact ⟨[],H,.start,fun y => by simp,fun y _ => by simp [rounds]⟩
  | succ t ih =>
    obtain ⟨w₀,K₀,p₀,le₀,eq₀⟩ := ih (around F)
    have inner : ∀ G : List Point, (∀ x ∈ G, x ∈ F) → ∃ w K, Play H w K ∧ (∀ y, w₀.count y ≤ w.count y) ∧
        (∀ y, w.count y ≤ (rounds H (t+1)).2 y) ∧ ∀ y ∈ G, w.count y = (rounds H (t+1)).2 y := by
      intro G
      induction G with
      | nil => exact fun _ => ⟨w₀,K₀,p₀,fun _ => Nat.le_refl _,
          fun y => Nat.le_trans (le₀ y) (mono_succ H t y),fun y hy => by cases hy⟩
      | cons x G ihG =>
        intro sub
        obtain ⟨w,K,p,ge,le,eq⟩ := ihG (fun z hz => sub z (List.mem_cons_of_mem _ hz))
        by_cases fin : w.count x = (rounds H (t+1)).2 x
        · refine ⟨w,K,p,ge,le,fun y hy => ?_⟩
          rcases List.mem_cons.mp hy with e | hy
          · rw [e]; exact fin
          · exact eq y hy
        have xF := sub x List.mem_cons_self
        have old (y : Point) (hy : y ∈ [x,(x.1+1,x.2),(x.1-1,x.2),(x.1,x.2+1),(x.1,x.2-1)]) :
            (rounds H t).2 y ≤ w.count y := (eq₀ y (mem_around xF hy)) ▸ ge y
        have h0 := old x (by simp)
        have h1 := old (x.1+1,x.2) (by simp)
        have h2 := old (x.1-1,x.2) (by simp)
        have h3 := old (x.1,x.2+1) (by simp)
        have h4 := old (x.1,x.2-1) (by simp)
        have hi := le x
        have c := fires_cases (rounds H t).1 x
        have rm := mass H t x
        have pm := play_mass p x
        have now : (rounds H (t+1)).2 x = (rounds H t).2 x + fires (rounds H t).1 x := rfl
        have en : 4 ≤ K x := by omega
        refine ⟨w ++ [x],fireOne K x,p.fire en,fun y => ?_,fun y => ?_,fun y hy => ?_⟩
        · rw [count_snoc]; exact Nat.le_trans (ge y) (Nat.le_add_right _ _)
        · rw [count_snoc]
          by_cases e : x = y
          · subst e
            have self : ind x x = 1 := by simp [ind]
            omega
          · have self : ind x y = 0 := by simp [ind, e]
            have := le y
            omega
        · rw [count_snoc]
          by_cases e : x = y
          · subst e
            have self : ind x x = 1 := by simp [ind]
            omega
          · have self : ind x y = 0 := by simp [ind, e]
            rcases List.mem_cons.mp hy with e' | hy
            · exact absurd e'.symm e
            · have := eq y hy
              omega
    obtain ⟨w,K,p,_,le,eq⟩ := inner F (fun _ h => h)
    exact ⟨w,K,p,le,eq⟩

/-- The two readings of the odometer have the same finite lower bounds, at every site. -/
theorem same_supremum (H : Grid) (x : Point) (k : Nat) :
    (∃ t, k ≤ (rounds H t).2 x) ↔ ∃ w K, Play H w K ∧ k ≤ w.count x := by
  constructor
  · rintro ⟨t,ht⟩
    obtain ⟨w,K,p,_,eq⟩ := play_reach H t [x]
    exact ⟨w,K,p,by rw [eq x (by simp)]; exact ht⟩
  · rintro ⟨w,K,p,h⟩
    exact ⟨w.length,Nat.le_trans h (play_le p x)⟩

/-- `finiteAt` = finiteness of the supremum over finite legal sequences. -/
theorem finiteAt_iff_plays (H : Grid) (x : Point) :
    finiteAt H x ↔ ∃ B : Nat, ∀ w K, Play H w K → w.count x ≤ B := by
  constructor
  · rintro ⟨B,hB⟩
    exact ⟨B,fun w K p => Nat.le_trans (play_le p x) (hB _)⟩
  · rintro ⟨B,hB⟩
    refine ⟨B,fun t => ?_⟩
    obtain ⟨w,K,p,_,eq⟩ := play_reach H t [x]
    rw [← eq x (by simp)]
    exact hB w K p

#print axioms same_supremum
#print axioms finiteAt_iff_plays
end AuditWords
