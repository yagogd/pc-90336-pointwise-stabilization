import Std

/-! Sparse finite systems of weak and strict affine inequalities.
A variable assignment represents rationals with a common positive
denominator. All operations below, including later elimination and
reconstruction, are on unbounded exact integers. -/

namespace Arena.Linear

abbrev Terms := List (Nat × Int)
abbrev Form := Int × Terms
abbrev Ineq := Bool × Form
abbrev System := List Ineq
abbrev Witness := Int × Terms

def sumTerms (xs : Terms) (u : Nat → Int) : Int :=
  xs.foldr (fun a z => a.2 * u a.1 + z) 0

def val (f : Form) (k : Int) (u : Nat → Int) : Int :=
  f.1*k + sumTerms f.2 u

def Pass (strict : Bool) (x : Int) : Prop :=
  0 ≤ x ∧ (strict = true → 0 < x)

def Holds (r : Ineq) (k : Int) (u : Nat → Int) : Prop :=
  Pass r.1 (val r.2 k u)

def Feasible (s : System) : Prop :=
  ∃ k : Int, 0 < k ∧ ∃ u : Nat → Int, ∀ r ∈ s, Holds r k u

def read (xs : Terms) (j : Nat) : Int :=
  xs.foldr (fun a z => if j = a.1 then a.2 else z) 0

def Valid (s : System) (w : Witness) : Prop :=
  0 < w.1 ∧ ∀ r ∈ s, Holds r w.1 (read w.2)

def const (c : Int) : Form := (c,[])
def var (i : Nat) : Form := (0,[(i,1)])
def add (f g : Form) : Form := (f.1 + g.1,f.2 ++ g.2)
def scaleTerms (a : Int) (xs : Terms) : Terms := xs.map fun t => (t.1,a*t.2)
def scale (a : Int) (f : Form) : Form := (a*f.1,scaleTerms a f.2)
def sub (f g : Form) : Form := add f (scale (-1) g)
def le (f g : Form) : Ineq := (false,sub g f)
def lt (f g : Form) : Ineq := (true,sub g f)
def eq (f g : Form) : System := [le f g,le g f]

variable {s : System} {w : Witness} {a b d : Int} {p q : Bool}

theorem Valid.feasible (h : Valid s w) : Feasible s :=
  ⟨w.1,h.1,read w.2,h.2⟩

@[simp] theorem pass_false (x : Int) : Pass false x ↔ 0 ≤ x := by simp [Pass]
@[simp] theorem pass_true (x : Int) : Pass true x ↔ 0 < x := by simp [Pass]; omega

theorem Pass.positive (p : Bool) (hx : 0 < a) : Pass p a := ⟨Int.le_of_lt hx,fun _ => hx⟩
theorem Pass.plus (ha : Pass p a) (hb : Pass q b) : Pass (p || q) (a+b) := by
  obtain ⟨na,pa⟩ := ha
  obtain ⟨nb,pb⟩ := hb
  refine ⟨by omega,fun e => ?_⟩
  rcases Bool.or_eq_true _ _ |>.mp e with e | e
  · have := pa e; omega
  · have := pb e; omega

theorem Pass.mul (ha : Pass p a) (hd : 0 < d) : Pass p (d*a) :=
  ⟨Int.mul_nonneg (Int.le_of_lt hd) ha.1,fun e => Int.mul_pos hd (ha.2 e)⟩

theorem Pass.cancel (ha : Pass p (d*a)) (hd : 0 < d) : Pass p a := by
  have na := Int.le_of_mul_le_mul_left (show d*0 ≤ d*a by simpa using ha.1) hd
  refine ⟨na,fun e => ?_⟩
  have := ha.2 e
  by_cases z : a = 0
  · simp [z] at this
  · omega

@[simp] theorem sum_nil (u : Nat → Int) : sumTerms [] u = 0 := rfl
@[simp] theorem sum_cons (a : Nat × Int) (xs : Terms) (u : Nat → Int) :
    sumTerms (a::xs) u = a.2*u a.1 + sumTerms xs u := rfl

theorem sum_append (xs ys : Terms) (u : Nat → Int) :
    sumTerms (xs ++ ys) u = sumTerms xs u + sumTerms ys u := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp only [List.cons_append,sum_cons,ih,Int.add_assoc]

theorem sum_scale (a : Int) (xs : Terms) (u : Nat → Int) :
    sumTerms (scaleTerms a xs) u = a * sumTerms xs u := by
  induction xs with
  | nil => simp [scaleTerms]
  | cons t xs ih =>
    change a*t.2*u t.1 + sumTerms (scaleTerms a xs) u = _
    rw [ih,sum_cons,Int.mul_add,Int.mul_assoc]

@[simp] theorem val_const (c k : Int) (u : Nat → Int) : val (const c) k u = c*k := by
  simp [val,const]

@[simp] theorem val_var (i : Nat) (k : Int) (u : Nat → Int) : val (var i) k u = u i := by
  simp [val,var]

@[simp] theorem val_add (f g : Form) (k : Int) (u : Nat → Int) :
    val (add f g) k u = val f k u + val g k u := by
  simp only [val,add,sum_append,Int.add_mul]; omega

@[simp] theorem val_scale (a : Int) (f : Form) (k : Int) (u : Nat → Int) :
    val (scale a f) k u = a * val f k u := by
  simp only [val,scale,sum_scale,Int.mul_add,Int.mul_assoc]

@[simp] theorem val_sub (f g : Form) (k : Int) (u : Nat → Int) :
    val (sub f g) k u = val f k u - val g k u := by
  rw [sub,val_add,val_scale,Int.neg_mul,Int.one_mul]; omega

@[simp] theorem holds_le (f g : Form) (k : Int) (u : Nat → Int) :
    Holds (le f g) k u ↔ val f k u ≤ val g k u := by
  simp only [Holds,le,pass_false,val_sub]; omega

@[simp] theorem holds_lt (f g : Form) (k : Int) (u : Nat → Int) :
    Holds (lt f g) k u ↔ val f k u < val g k u := by
  simp only [Holds,lt,pass_true,val_sub]; omega

@[simp] theorem holds_eq (f g : Form) (k : Int) (u : Nat → Int) :
    (∀ r ∈ eq f g, Holds r k u) ↔ val f k u = val g k u := by
  simp [eq]; omega

@[simp] theorem holds_append (s t : System) (k : Int) (u : Nat → Int) :
    (∀ r ∈ s ++ t, Holds r k u) ↔ (∀ r ∈ s, Holds r k u) ∧ ∀ r ∈ t, Holds r k u := by
  simp [or_imp,forall_and]

end Arena.Linear
