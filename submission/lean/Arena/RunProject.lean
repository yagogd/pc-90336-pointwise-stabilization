import Arena.RunSimplify

/-! Efficient variants of the same Presburger primitives. Split the
outer disjunction before finding the columns to project. Each surviving
column is projected once, and only in clauses where it occurs. -/

namespace Arena.Runtime.Fast

open Arena.Presburger

def unchanged (i : Nat) (c : Clause) : Bool :=
  c.all fun l => decide (coeff i l = 0)

def nextClause (i : Nat) (c : Clause) : Formula :=
  if unchanged i c then [c] else projectClause i c

theorem sat_nextClause (i : Nat) (c : Clause) (ρ : Env) :
    Sat (nextClause i c) ρ ↔ ∃ x, Valid c (put ρ i x) := by
  rw [nextClause]
  split
  next quiet =>
    have self : put ρ i (ρ i) = ρ := by
      funext j
      by_cases e : j = i <;> simp [e,put]
    simp only [sat_cons,sat_nil,or_false]
    constructor
    · exact fun h => ⟨ρ i,by rwa [self]⟩
    · rintro ⟨x,h⟩ l m
      have z := of_decide_eq_true (List.all_eq_true.mp quiet l m)
      have eq : value l.2.2 (put ρ i x) = value l.2.2 ρ := by
        have a := value_put l ρ i (ρ i)
        rw [self,z,Int.zero_mul,Int.zero_add] at a
        rw [value_put,z,Int.zero_mul,Int.zero_add,a]
      have t := h l m
      rwa [Holds,eq] at t
  next => exact sat_projectClause

def cut (i : Nat) (s : Formula) : Formula := simplify (s.flatMap (nextClause i))

theorem sat_cut (i : Nat) (s : Formula) (ρ : Env) :
    Sat (cut i s) ρ ↔ ∃ x, Sat s (put ρ i x) := by
  rw [cut,sat_simplify]
  constructor
  · rintro ⟨d,hd,ok⟩
    obtain ⟨c,hc,hd⟩ := List.mem_flatMap.mp hd
    obtain ⟨x,hx⟩ := (sat_nextClause i c ρ).mp ⟨d,hd,ok⟩
    exact ⟨x,c,hc,hx⟩
  · rintro ⟨x,c,hc,ok⟩
    obtain ⟨d,hd,v⟩ := (sat_nextClause i c ρ).mpr ⟨x,ok⟩
    exact ⟨d,List.mem_flatMap.mpr ⟨c,hc,hd⟩,v⟩

def block (is : List Nat) (s : Formula) : Formula := is.foldr cut s

theorem sat_block (is : List Nat) (s : Formula) (ρ : Env) :
    Sat (block is s) ρ ↔ ∃ τ, Sat s (patch ρ is τ) := by
  rw [← sat_projectMany]
  induction is generalizing ρ with
  | nil => rfl
  | cons i is ih =>
    change Sat (cut i (block is s)) ρ ↔ Sat (project i (projectMany is s)) ρ
    rw [sat_cut,sat_project]
    exact exists_congr (fun _ => ih _)

def checkClause (c : Clause) : Bool :=
  evaluate (block (Presburger.variables [c]).eraseDups [c])

theorem checkClause_iff (c : Clause) : checkClause c = true ↔ ∃ ρ, Valid c ρ := by
  rw [checkClause,evaluate_iff,sat_block]
  constructor
  · rintro ⟨τ,h⟩
    exact ⟨_,by simpa only [sat_cons,sat_nil,or_false] using h⟩
  · rintro ⟨τ,h⟩
    refine ⟨τ,(sat_congr (fun i hi => ite_eq_left (List.mem_eraseDups.mpr hi))).mpr ?_⟩
    simpa only [sat_cons,sat_nil,or_false] using h

def check (s : Formula) : Bool := (simplify s).any checkClause

theorem check_iff (s : Formula) : check s = true ↔ ∃ ρ, Sat s ρ := by
  simp only [check,List.any_eq_true,checkClause_iff]
  constructor
  · rintro ⟨c,m,ρ,h⟩
    exact ⟨ρ,(sat_simplify s ρ).mp ⟨c,m,h⟩⟩
  · rintro ⟨ρ,h⟩
    obtain ⟨c,m,v⟩ := (sat_simplify s ρ).mpr h
    exact ⟨c,m,ρ,v⟩

theorem check_eq (s : Formula) : check s = feasible s :=
  Bool.eq_iff_iff.mpr ((check_iff s).trans feasible_iff.symm)

def join (s t : Formula) : Formula := simplify (both s t)

theorem sat_join (s t : Formula) (ρ : Env) :
    Sat (join s t) ρ ↔ Sat s ρ ∧ Sat t ρ :=
  (sat_simplify ..).trans sat_both

def negate (s : Formula) : Formula :=
  (simplify s).foldr (fun c acc => join (failClause c) acc) truth

theorem sat_negate (s : Formula) (ρ : Env) : Sat (negate s) ρ ↔ ¬ Sat s ρ := by
  rw [negate,← sat_simplify s ρ]
  generalize simplify s = t
  induction t with
  | nil => simp
  | cons c t ih =>
    simp only [List.foldr_cons,sat_join,sat_failClause,ih,sat_cons,not_or]

def allOf (ts : List Formula) : Formula := ts.foldr join truth

theorem sat_allOf (ts : List Formula) (ρ : Env) :
    Sat (allOf ts) ρ ↔ ∀ s ∈ ts, Sat s ρ := by
  induction ts with
  | nil => simp [allOf]
  | cons s ts ih =>
    change Sat (join s (allOf ts)) ρ ↔ _
    rw [sat_join,ih,List.forall_mem_cons]

#print axioms check_eq

end Arena.Runtime.Fast
