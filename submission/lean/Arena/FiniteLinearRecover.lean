import Arena.FiniteLinearCut
import Arena.FiniteLinearElim

/-! Effective reconstruction of one eliminated variable while keeping a
common positive denominator. -/

namespace Arena.Linear

def rest (i : Nat) (w : Witness) (r : Ineq) : Int :=
  val (drop i r).2 w.1 (read w.2)

def fine (i : Nat) (w : Witness) (s : System) : Int :=
  s.foldr (fun r z => ((coef i r).natAbs : Int) + (rest i w r).natAbs + z) 1

def passes (p : Bool) (x : Int) : Bool := decide (0 ≤ x) && (!p || decide (0 < x))

def Meets (i : Nat) (w : Witness) (z : Slot) (r : Ineq) : Prop :=
  Pass r.1 (margin (coef i r) (rest i w r) z)

def adjust (i : Nat) (w : Witness) (M : Int) (r : Ineq) (z : Slot) : Slot :=
  bif passes r.1 (margin (coef i r) (rest i w r) z) then z else
    cut r.1 (coef i r) (rest i w r) M

def choose (i : Nat) (w : Witness) (M : Int) (ls : System) : Slot :=
  ls.foldr (adjust i w M) (-M,1)

def slot (i : Nat) (s : System) (w : Witness) : Slot :=
  choose i w (fine i w s) (lowers i s)

def extend (i : Nat) (w : Witness) (z : Slot) : Witness :=
  (z.2 * w.1,(i,z.1) :: scaleTerms z.2 w.2)

def recover (i : Nat) (s : System) (w : Witness) : Witness :=
  extend i w (slot i s w)

variable {r n p : Ineq} {s : System} {i : Nat} {w : Witness} {z : Slot}

@[simp] theorem passes_iff (p : Bool) (x : Int) : passes p x = true ↔ Pass p x := by
  cases p <;> simp [passes,Pass]

theorem fine_cons (i : Nat) (w : Witness) (r : Ineq) (s : System) :
    fine i w (r::s) = ((coef i r).natAbs : Int) + (rest i w r).natAbs + fine i w s := rfl

theorem fine_pos (i : Nat) (w : Witness) (s : System) : 0 < fine i w s := by
  induction s with
  | nil => exact Int.zero_lt_one
  | cons r s ih => rw [fine_cons]; omega

theorem fine_bounds (i : Nat) (w : Witness) (hr : r ∈ s) :
    -fine i w s < coef i r ∧ -fine i w s < rest i w r := by
  induction s with
  | nil => contradiction
  | cons a s ih =>
    rw [fine_cons]
    rcases List.mem_cons.mp hr with e | e
    · subst a
      have := fine_pos i w s
      omega
    · have := ih e; omega

theorem choose_spec (hw : Valid (eliminate i s) w) (ls : System)
    (inc : ∀ r ∈ ls, r ∈ lowers i s) :
    let z := choose i w (fine i w s) ls
    0 < z.2 ∧ (∀ r ∈ ls, Meets i w z r) ∧ ∀ n ∈ uppers i s, Meets i w z n := by
  have hm := fine_pos i w s
  induction ls with
  | nil =>
    refine ⟨Int.zero_lt_one,(fun _ e => nomatch e),?_⟩
    intro n mn
    obtain ⟨hn,cn⟩ := mem_uppers.mp mn
    exact start_upper n.1 cn hm (fine_bounds i w hn).2
  | cons p ls ih =>
    have mp := inc p (List.mem_cons_self ..)
    have cp := (mem_lowers.mp mp).2
    let z := choose i w (fine i w s) ls
    obtain ⟨hz,hl,hu⟩ := ih (fun r mr => inc r (List.mem_cons_of_mem _ mr))
    have step : choose i w (fine i w s) (p::ls) = adjust i w (fine i w s) p z := rfl
    simp only [step,adjust]
    cases hit : passes p.1 (margin (coef i p) (rest i w p) z) with
    | true =>
      simp only [Bool.cond_true]
      refine ⟨hz,?_,hu⟩
      intro r mr
      rcases List.mem_cons.mp mr with he | he
      · subst r; exact (passes_iff _ _).mp hit
      · exact hl r he
    | false =>
      simp only [Bool.cond_false]
      have miss : ¬ Meets i w z p := fun h => by
        have := (passes_iff _ _).mpr h
        rw [hit] at this
        contradiction
      refine ⟨cut_positive _ _ cp hm,?_,?_⟩
      · intro r mr
        rcases List.mem_cons.mp mr with he | he
        · subst r; exact cut_hits _ _ _ cp
        · have cr := (mem_lowers.mp (inc r mr)).2
          exact cut_lower cp cr hm hz miss (hl r he)
      · intro n mn
        have pairOK := hw.2 _ (mem_pair mp mn)
        unfold Holds at pairOK
        rw [val_pair] at pairOK
        exact cut_upper hm (fine_bounds i w (mem_uppers.mp mn).1).1 pairOK

theorem slot_spec (hw : Valid (eliminate i s) w) :
    0 < (slot i s w).2 ∧ ∀ r ∈ s, Meets i w (slot i s w) r := by
  obtain ⟨hz,hl,hu⟩ := choose_spec hw (lowers i s) (fun _ h => h)
  refine ⟨hz,?_⟩
  intro r hr
  rcases Int.lt_trichotomy (coef i r) 0 with lt | eq | gt
  · exact hu _ (mem_uppers.mpr ⟨hr,lt⟩)
  · have ok := hw.2 _ (mem_drop hr eq)
    unfold Meets margin
    rw [eq,Int.zero_mul,Int.zero_add]
    exact Pass.mul ok hz
  · exact hl _ (mem_lowers.mpr ⟨hr,gt⟩)

@[simp] theorem read_cons (a : Nat × Int) (xs : Terms) (j : Nat) :
    read (a::xs) j = if j = a.1 then a.2 else read xs j := rfl

theorem read_scale (d : Int) (xs : Terms) (j : Nat) :
    read (scaleTerms d xs) j = d * read xs j := by
  induction xs with
  | nil => simp [read,scaleTerms]
  | cons a xs ih =>
    change read ((a.1,d*a.2)::scaleTerms d xs) j = _
    simp only [read_cons,ih]
    split <;> rfl

theorem read_extend (i : Nat) (w : Witness) (z : Slot) :
    read (extend i w z).2 = assign (read w.2) i z.1 z.2 := by
  funext j
  simp only [extend,read_cons,read_scale,assign]

theorem extend_spec (hw : 0 < w.1) (hz : 0 < z.2) (ok : ∀ r ∈ s, Meets i w z r) :
    Valid s (extend i w z) := by
  refine ⟨Int.mul_pos hz hw,?_⟩
  intro r hr
  unfold Holds
  rw [read_extend]
  change Pass _ (val _ (z.2*w.1) _)
  rw [val_assign i r]
  exact ok r hr

theorem recover_spec (hw : Valid (eliminate i s) w) : Valid s (recover i s w) :=
  extend_spec hw.1 (slot_spec hw).1 (slot_spec hw).2

theorem feasible_eliminate_iff (i : Nat) (s : System) :
    Feasible s ↔ Feasible (eliminate i s) := by
  refine ⟨fun h => h.eliminate i,?_⟩
  rintro ⟨k,hk,u,ok⟩
  let xs := (eliminate i s).flatMap (fun r => r.2.2.map (fun t => (t.1,u t.1)))
  have read_eq (j : Nat) (h : ∃ r ∈ eliminate i s, ∃ t ∈ r.2.2, t.1 = j) :
      read xs j = u j := by
    have mem : (j,u j) ∈ xs := by
      obtain ⟨r,hr,t,ht,rfl⟩ := h
      exact List.mem_flatMap.mpr ⟨r,hr,List.mem_map.mpr ⟨t,ht,rfl⟩⟩
    have all : ∀ a ∈ xs, a.2 = u a.1 := by
      intro a ha
      obtain ⟨r,_,hma⟩ := List.mem_flatMap.mp ha
      obtain ⟨t,_,rfl⟩ := List.mem_map.mp hma
      rfl
    clear h
    generalize xs = ys at mem all ⊢
    induction ys with
    | nil => contradiction
    | cons a xs ih =>
      rw [read_cons]
      split
      · rename_i e; rw [e]; exact all _ (List.mem_cons_self ..)
      · rename_i e
        exact ih ((List.mem_cons.mp mem).resolve_left (fun h => e (congrArg Prod.fst h)))
          (fun b hb => all b (List.mem_cons_of_mem _ hb))
  have valid : Valid (eliminate i s) (k,xs) := by
    refine ⟨hk,fun r hr => ?_⟩
    have agree : ∀ t ∈ r.2.2, read xs t.1 = u t.1 :=
      fun t ht => read_eq _ ⟨r,hr,t,ht,rfl⟩
    have sums : sumTerms r.2.2 (read xs) = sumTerms r.2.2 u := by
      generalize r.2.2 = ts at agree ⊢
      induction ts with
      | nil => rfl
      | cons a ts ih =>
        rw [sum_cons,sum_cons,agree a (List.mem_cons_self ..),
          ih (fun t ht => agree t (List.mem_cons_of_mem _ ht))]
    change Pass r.1 (r.2.1*k + sumTerms r.2.2 (read xs))
    rw [sums]
    exact ok _ hr
  exact (recover_spec valid).feasible

end Arena.Linear
