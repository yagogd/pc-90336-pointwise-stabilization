import Arena.FiniteLinearElim

/-!
Quantifier-free Presburger formulas with arbitrarily many free variables.

A literal has a natural modulus, an independent polarity bit and a sparse
integral form. Modulus zero denotes nonnegativity. A positive modulus tests
divisibility. This convention is internal to the literal encoding. In the
public API, divisibility by zero means equality to zero.

A formula is a disjunction of finite conjunctions. Empty disjunctions and
empty conjunctions are false and true respectively. No closure convention
for the variables is assumed.
-/

namespace Arena.Presburger

abbrev Env := Nat → Int
abbrev Form := Linear.Form
abbrev Lit := Nat × Bool × Form
abbrev Clause := List Lit
abbrev Formula := List Clause

def put (ρ : Env) (i : Nat) (x : Int) : Env := fun j => if j = i then x else ρ j

def patch (ρ : Env) (is : List Nat) (σ : Env) : Env :=
  fun i => if i ∈ is then σ i else ρ i

def value (f : Form) (ρ : Env) : Int := Linear.val f 1 ρ

def Atom (m : Nat) (x : Int) : Prop := if m = 0 then 0 ≤ x else (m:Int) ∣ x
def Holds (l : Lit) (ρ : Env) : Prop := l.2.1 = true ↔ Atom l.1 (value l.2.2 ρ)
def Valid (c : Clause) (ρ : Env) : Prop := ∀ l ∈ c, Holds l ρ
def Sat (s : Formula) (ρ : Env) : Prop := ∃ c ∈ s, Valid c ρ

def lit (l : Lit) : Formula := [[l]]
def truth : Formula := [[]]
def both (s t : Formula) : Formula := s.flatMap fun c => t.map fun d => c ++ d
def flip (l : Lit) : Lit := (l.1,!l.2.1,l.2.2)
def failClause (c : Clause) : Formula := c.map fun l => [flip l]
def opposite (s : Formula) : Formula := s.foldr (fun c acc => both (failClause c) acc) truth

variable {ρ : Env} {i j m : Nat} {s t : Formula} {c d : Clause} {l : Lit} {f g : Form} {a : Int}

@[simp] theorem put_here : put ρ i a i = a := by simp [put]
theorem put_other (h : j ≠ i) : put ρ i a j = ρ j := ite_eq_right h

@[simp] theorem value_const : value (Linear.const a) ρ = a := by simp [value]
@[simp] theorem value_var : value (Linear.var i) ρ = ρ i := Linear.val_var i 1 ρ
@[simp] theorem value_add : value (Linear.add f g) ρ = value f ρ + value g ρ :=
  Linear.val_add _ _ _ _
@[simp] theorem value_scale : value (Linear.scale a f) ρ = a * value f ρ :=
  Linear.val_scale _ _ _ _
@[simp] theorem value_sub : value (Linear.sub f g) ρ = value f ρ - value g ρ :=
  Linear.val_sub _ _ _ _

@[simp] theorem atom_zero : Atom 0 a ↔ 0 ≤ a := Iff.rfl
theorem atom_mod (hm : 0 < m) : Atom m a ↔ (m:Int) ∣ a := by
  simp only [Atom,ite_eq_right (Nat.ne_of_gt hm)]

@[simp] theorem holds_pos : Holds (m,true,f) ρ ↔ Atom m (value f ρ) := by simp [Holds]
@[simp] theorem holds_neg : Holds (m,false,f) ρ ↔ ¬ Atom m (value f ρ) := by simp [Holds]
@[simp] theorem holds_flip : Holds (flip l) ρ ↔ ¬ Holds l ρ := by
  rcases l with ⟨m,(_|_),f⟩ <;> simp [flip]

@[simp] theorem valid_nil : Valid [] ρ := by simp [Valid]
@[simp] theorem valid_cons : Valid (l::c) ρ ↔ Holds l ρ ∧ Valid c ρ := by simp [Valid]
@[simp] theorem valid_append : Valid (c++d) ρ ↔ Valid c ρ ∧ Valid d ρ := by
  simp [Valid,or_imp,forall_and]

@[simp] theorem sat_nil : ¬ Sat [] ρ := by simp [Sat]
@[simp] theorem sat_truth : Sat truth ρ := by simp [Sat,truth]
@[simp] theorem sat_lit : Sat (lit l) ρ ↔ Holds l ρ := by simp [Sat,lit]
@[simp] theorem sat_cons : Sat (c::s) ρ ↔ Valid c ρ ∨ Sat s ρ := by simp [Sat]
@[simp] theorem sat_append : Sat (s++t) ρ ↔ Sat s ρ ∨ Sat t ρ := by
  simp [Sat,or_and_right,exists_or]
@[simp] theorem sat_both : Sat (both s t) ρ ↔ Sat s ρ ∧ Sat t ρ := by
  constructor
  · rintro ⟨e,he,h⟩
    obtain ⟨c,hc,he⟩ := List.mem_flatMap.mp he
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp he
    exact ⟨⟨c,hc,(valid_append.mp h).1⟩,⟨d,hd,(valid_append.mp h).2⟩⟩
  · rintro ⟨⟨c,hc,vc⟩,⟨d,hd,vd⟩⟩
    exact ⟨c++d,List.mem_flatMap.mpr ⟨c,hc,List.mem_map.mpr ⟨d,hd,rfl⟩⟩,
      valid_append.mpr ⟨vc,vd⟩⟩

@[simp] theorem sat_failClause : Sat (failClause c) ρ ↔ ¬ Valid c ρ := by
  change (∃ d ∈ c.map (fun k => [flip k]), Valid d ρ) ↔ ¬ (∀ k ∈ c, Holds k ρ)
  constructor
  · rintro ⟨d,hd,h⟩ all
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hd
    exact (holds_flip.mp (valid_cons.mp h).1) (all _ hl)
  · intro no
    apply Classical.byContradiction
    intro bad
    exact no (fun k hk => Classical.byContradiction fun h =>
      bad ⟨[flip k],List.mem_map.mpr ⟨k,hk,rfl⟩,valid_cons.mpr ⟨holds_flip.mpr h,valid_nil⟩⟩)

@[simp] theorem sat_opposite : Sat (opposite s) ρ ↔ ¬ Sat s ρ := by
  induction s with
  | nil => simp [opposite]
  | cons c s ih =>
    change Sat (both (failClause c) (opposite s)) ρ ↔ _
    rw [sat_both,sat_failClause,ih,sat_cons,not_or]

end Arena.Presburger
