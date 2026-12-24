import Arena.FiniteLinearRecover

/-! A two-pass Fourier–Motzkin decision procedure with finite witnesses.
The forward fold stores the eliminated systems. A second fold reconstructs
one value per variable. Neither pass uses unbounded search. -/

namespace Arena.Linear

abbrev Frame := Nat × System
abbrev Stage := System × List Frame

def unique (xs : List Nat) : List Nat :=
  xs.foldr (fun i l => bif l.any (fun j => decide (j = i)) then l else i::l) []

def vars (s : System) : List Nat :=
  unique (s.flatMap (fun r => r.2.2.map Prod.fst))

def advance (z : Stage) (i : Nat) : Stage :=
  (eliminate i z.1,(i,z.1)::z.2)

def prepare (xs : List Nat) (s : System) : Stage :=
  xs.foldl advance (s,[])

def project (xs : List Nat) (s : System) : System :=
  (prepare xs s).1

def backward (w : Witness) (f : Frame) : Witness :=
  recover f.1 f.2 w

def rebuild (xs : List Nat) (s : System) (w : Witness) : Witness :=
  (prepare xs s).2.foldl backward w

def build (s : System) : Witness :=
  rebuild (vars s) s (1,[])

def check (s : System) (w : Witness) : Bool :=
  decide (0 < w.1) && s.all (fun r => passes r.1 (val r.2 w.1 (read w.2)))

def solve (s : System) : Bool := check s (build s)

variable {s : System} {xs : List Nat} {w : Witness}

@[simp] theorem mem_unique (j : Nat) (xs : List Nat) : j ∈ unique xs ↔ j ∈ xs := by
  induction xs generalizing j with
  | nil => simp [unique]
  | cons i xs ih =>
    change j ∈ (bif (unique xs).any (fun t => decide (t = i)) then unique xs else i::unique xs) ↔ _
    cases h : (unique xs).any (fun t => decide (t = i)) with
    | false => simp [ih]
    | true =>
      simp only [List.any_eq_true,decide_eq_true_eq] at h
      obtain ⟨_,hi,rfl⟩ := h
      simp only [Bool.cond_true,List.mem_cons,ih]
      exact ⟨Or.inr,fun h => h.elim (fun e => e.symm ▸ (ih _).mp hi) id⟩

theorem scoped_vars (s : System) : Scoped (vars s) s := by
  intro r hr a ha
  exact (mem_unique _ _).mpr (List.mem_flatMap.mpr ⟨_,hr,List.mem_map.mpr ⟨a,ha,rfl⟩⟩)

private theorem stack (xs : List Nat) (s : System) (fs : List Frame) :
    xs.foldl advance (s,fs) = ((prepare xs s).1,(prepare xs s).2 ++ fs) := by
  induction xs generalizing s fs with
  | nil => rfl
  | cons i xs ih =>
    change xs.foldl advance (eliminate i s,(i,s)::fs) =
      ((xs.foldl advance (eliminate i s,[(i,s)])).1,
       (xs.foldl advance (eliminate i s,[(i,s)])).2 ++ fs)
    rw [ih,ih _ [(i,s)]]
    simp only [List.append_assoc,List.cons_append,List.nil_append]

theorem prepare_cons (i : Nat) (xs : List Nat) (s : System) :
    prepare (i::xs) s = ((prepare xs (eliminate i s)).1,
      (prepare xs (eliminate i s)).2 ++ [(i,s)]) :=
  stack xs (eliminate i s) [(i,s)]

@[simp] theorem project_nil (s : System) : project [] s = s := rfl
@[simp] theorem project_cons (i : Nat) (xs : List Nat) (s : System) :
    project (i::xs) s = project xs (eliminate i s) := by
  rw [project,prepare_cons]; rfl

@[simp] theorem rebuild_nil (s : System) (w : Witness) : rebuild [] s w = w := rfl
@[simp] theorem rebuild_cons (i : Nat) (xs : List Nat) (s : System) (w : Witness) :
    rebuild (i::xs) s w = recover i s (rebuild xs (eliminate i s) w) := by
  rw [rebuild,prepare_cons]
  simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,backward,rebuild]

theorem feasible_project_iff (xs : List Nat) (s : System) :
    Feasible s ↔ Feasible (project xs s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons i xs ih => rw [project_cons,← ih,← feasible_eliminate_iff]

theorem rebuild_spec (hw : Valid (project xs s) w) : Valid s (rebuild xs s w) := by
  induction xs generalizing s with
  | nil => exact hw
  | cons i xs ih =>
    rw [rebuild_cons]
    rw [project_cons] at hw
    exact recover_spec (ih hw)

theorem rebuild_preserves (hw : Valid (project xs s) w) :
    ∃ d : Int, 0 < d ∧ (rebuild xs s w).1 = d*w.1 ∧
      ∀ j ∉ xs, read (rebuild xs s w).2 j = d*read w.2 j := by
  induction xs generalizing s with
  | nil => exact ⟨1,by decide,by simp,by simp⟩
  | cons i xs ih =>
    rw [project_cons] at hw
    obtain ⟨d,hd,den,kept⟩ := ih hw
    let u := rebuild xs (eliminate i s) w
    let z := slot i s u
    have hz : 0 < z.2 := (slot_spec (rebuild_spec hw)).1
    rw [rebuild_cons]
    refine ⟨z.2*d,Int.mul_pos hz hd,?_,?_⟩
    · change z.2 * (rebuild xs (eliminate i s) w).1 = _
      rw [den,Int.mul_assoc]
    · intro j hj
      have ne : j ≠ i := fun e => hj (List.mem_cons.mpr (Or.inl e))
      have miss : j ∉ xs := fun h => hj (List.mem_cons_of_mem _ h)
      rw [recover,read_extend,assign,ite_eq_right ne,kept _ miss,Int.mul_assoc]

theorem closed_project (h : Scoped xs s) : Scoped [] (project xs s) := by
  induction xs generalizing s with
  | nil => exact h
  | cons i xs ih => rw [project_cons]; exact ih h.eliminate

theorem closed_valid (h : Scoped [] s) (hs : Feasible s) : Valid s (1,[]) := by
  obtain ⟨k,hk,u,ok⟩ := hs
  refine ⟨Int.zero_lt_one,?_⟩
  intro r hr
  have empty : r.2.2 = [] := by
    cases e : r.2.2 with
    | nil => rfl
    | cons a xs => exact False.elim (List.not_mem_nil (h r hr a (by rw [e]; exact List.mem_cons_self ..)))
  have orig := ok r hr
  simp only [Holds,val,empty,sum_nil,Int.add_zero,Int.mul_one] at orig ⊢
  rw [Int.mul_comm] at orig
  exact orig.cancel hk

theorem build_spec (h : Feasible s) : Valid s (build s) :=
  rebuild_spec (closed_valid (closed_project (scoped_vars s))
    ((feasible_project_iff (vars s) s).mp h))

@[simp] theorem check_iff (s : System) (w : Witness) : check s w = true ↔ Valid s w := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,passes_iff,Valid,Holds]

theorem solve_iff (s : System) : solve s = true ↔ Feasible s := by
  rw [solve,check_iff]
  exact ⟨Valid.feasible,build_spec⟩

end Arena.Linear
