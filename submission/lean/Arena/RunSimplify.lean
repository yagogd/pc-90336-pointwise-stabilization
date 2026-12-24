import Arena.FinitePresburgerBind

/-! Semantics-preserving simplification at runtime. Linear coefficients
are collected by variable, so canceled columns disappear. A constant
literal can then discharge a test or refute the entire clause. -/

namespace Arena.Runtime.Fast

open Arena.Presburger

def insertTerm (a : Nat × Int) : Linear.Terms → Linear.Terms
  | [] => if a.2 = 0 then [] else [a]
  | b::t =>
    if a.1 = b.1 then
      if a.2 + b.2 = 0 then t else (b.1,a.2+b.2)::t
    else b::insertTerm a t

def collect (xs : Linear.Terms) : Linear.Terms := xs.foldr insertTerm []

theorem sum_insert (a : Nat × Int) (xs : Linear.Terms) (ρ : Env) :
    Linear.sumTerms (insertTerm a xs) ρ = a.2 * ρ a.1 + Linear.sumTerms xs ρ := by
  induction xs with
  | nil =>
    rw [insertTerm]
    split <;> simp_all
  | cons b t ih =>
    rw [insertTerm,Linear.sum_cons]
    split
    next eq =>
      rw [eq]
      split
      next h =>
        have u := congrArg (fun z : Int => z * ρ b.1) h
        simp only [Int.add_mul,Int.zero_mul] at u
        omega
      next => simp only [Linear.sum_cons,Int.add_mul]; omega
    next => rw [Linear.sum_cons,ih]; omega

theorem sum_collect (xs : Linear.Terms) (ρ : Env) :
    Linear.sumTerms (collect xs) ρ = Linear.sumTerms xs ρ := by
  induction xs with
  | nil => rfl
  | cons a t ih =>
    change Linear.sumTerms (insertTerm a (collect t)) ρ = _
    rw [sum_insert,ih,Linear.sum_cons]

def canon (l : Lit) : Lit :=
  (l.1,l.2.1,l.2.2.1,collect l.2.2.2)

theorem canon_iff (l : Lit) (ρ : Env) : Holds (canon l) ρ ↔ Holds l ρ := by
  simp only [Holds,canon,value,Linear.val,sum_collect]

def fixed (l : Lit) : Bool := l.2.2.2.isEmpty || decide (l.1 = 1)

theorem fixed_iff (l : Lit) (ρ : Env) (eq : fixed l = true) :
    testLit l (fun _ => 0) = true ↔ Holds l ρ := by
  rw [testLit_iff]
  rcases Bool.or_eq_true _ _ |>.mp eq with e|e
  · have empty := List.isEmpty_iff.mp e
    simp only [Holds,value,Linear.val,empty,Linear.sum_nil]
  have one := of_decide_eq_true e
  simp [Holds,one,Atom]

def prepare (c : Clause) : Clause := (c.map canon).eraseDups

def active (c : Clause) : Clause := c.filter (fun l => !fixed l)

def accepted (c : Clause) : Bool := c.all (fun l => !fixed l || testLit l (fun _ => 0))

def consistent (c : Clause) : Bool := c.all (fun l => !c.contains (flip l))

def trim (c : Clause) : Option Clause :=
  let d := prepare c
  if accepted d && consistent (active d) then some (active d) else none

theorem prepare_iff (c : Clause) (ρ : Env) : Valid (prepare c) ρ ↔ Valid c ρ := by
  simp only [Valid,prepare,List.mem_eraseDups,List.forall_mem_map,canon_iff]

theorem active_iff (c : Clause) (ρ : Env) :
    Valid c ρ ↔ accepted c = true ∧ Valid (active c) ρ := by
  constructor
  · intro h
    refine ⟨List.all_eq_true.mpr (fun l m => ?_),fun l m => h l (List.mem_filter.mp m).1⟩
    cases e : fixed l with
    | true => simpa [e] using (fixed_iff l ρ e).mpr (h l m)
    | false => simp
  · rintro ⟨ok,h⟩ l m
    by_cases e : fixed l = true
    · have a := List.all_eq_true.mp ok l m
      exact (fixed_iff l ρ e).mp (by simpa [e] using a)
    exact h l (List.mem_filter.mpr ⟨m,by simp [Bool.eq_false_iff.mpr e]⟩)

theorem consistent_of_valid {c : Clause} {ρ : Env} (h : Valid c ρ) :
    consistent c = true := by
  apply List.all_eq_true.mpr
  intro l m
  have ne : flip l ∉ c := fun t => holds_flip.mp (h _ t) (h l m)
  simp [ne]

theorem trim_iff (c : Clause) (ρ : Env) :
    (∃ d, trim c = some d ∧ Valid d ρ) ↔ Valid c ρ := by
  rw [← prepare_iff c ρ,active_iff]
  simp only [trim]
  split
  next ok => simp [(Bool.and_eq_true _ _ |>.mp ok).1]
  next bad =>
    have no : accepted (prepare c) = true → ¬ Valid (active (prepare c)) ρ :=
      fun h v => bad ((Bool.and_eq_true _ _).mpr ⟨h,consistent_of_valid v⟩)
    simpa using no

def simplify (s : Formula) : Formula :=
  let d := (s.filterMap trim).eraseDups
  if d.contains [] then truth else d

theorem sat_simplify (s : Formula) (ρ : Env) : Sat (simplify s) ρ ↔ Sat s ρ := by
  let d := (s.filterMap trim).eraseDups
  have eq : Sat d ρ ↔ Sat s ρ := by
    constructor
    · rintro ⟨c,m,h⟩
      obtain ⟨a,ma,e⟩ := List.mem_filterMap.mp (List.mem_eraseDups.mp m)
      exact ⟨a,ma,(trim_iff a ρ).mp ⟨c,e,h⟩⟩
    · rintro ⟨a,ma,h⟩
      obtain ⟨c,e,hc⟩ := (trim_iff a ρ).mpr h
      exact ⟨c,List.mem_eraseDups.mpr (List.mem_filterMap.mpr ⟨a,ma,e⟩),hc⟩
  rw [← eq]
  change Sat (if d.contains [] then truth else d) ρ ↔ _
  split
  next e =>
    have h : Sat d ρ := ⟨[],by simpa using e,valid_nil⟩
    simp [h]
  next => rfl

end Arena.Runtime.Fast
