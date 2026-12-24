module

public import Mathlib.Computability.PartrecCode

/-!
Statements independent of the Arena library. Periods here are the actual
positive integers P,Q, with columns indexed from zero. At each round the
old heights determine all topplings. Arrivals are available next round.
-/
@[expose] public section

namespace Arena.Questions

abbrev Point := Int × Int
abbrev Grid := Point → Nat
abbrev Rectangle := Nat × Nat × List (List Nat)
abbrev Request := Rectangle × List (Point × Nat)

def tiled (a : Rectangle) (x : Point) : Nat :=
  let i := (x.1 % (a.1 : Int)).toNat
  let j := (x.2 % (a.2.1 : Int)).toNat
  (a.2.2.getD i []).getD j 0

def atOrigin (a : Rectangle) (m : Nat) (x : Point) : Nat :=
  tiled a x + if x = (0,0) then m else 0

def initial (z : Request) (x : Point) : Nat :=
  tiled z.1 x + (z.2.map fun p => if x = p.1 then p.2 else 0).sum

def fires (h : Grid) (x : Point) : Nat := if 4 ≤ h x then 1 else 0

def after (h : Grid) (x : Point) : Nat :=
  h x - 4 * fires h x +
    fires h (x.1+1,x.2) + fires h (x.1-1,x.2) +
    fires h (x.1,x.2+1) + fires h (x.1,x.2-1)

def rounds (h : Grid) : Nat → Grid × Grid
  | 0 => (h, fun _ => 0)
  | t+1 =>
    let s := rounds h t
    (after s.1, fun x => s.2 x + fires s.1 x)

/-- A bound for the cumulative number of topplings at one fixed site. -/
def finiteAt (h : Grid) (x : Point) : Prop :=
  ∃ B : Nat, ∀ t, (rounds h t).2 x ≤ B

def infiniteAt (h : Grid) (x : Point) : Prop :=
  ∀ k : Nat, 1 ≤ k → ∃ t, k ≤ (rounds h t).2 x

/-- Only the stable periodic table is input. The number added is quantified
after the choice of the table and before the choice of any site. -/
def Levine : Prop :=
  ∃ d : Rectangle → Bool, Primrec d ∧ ∀ a, 0 < a.1 → 0 < a.2.1 → (∀ x, tiled a x ≤ 3) →
    (d a = true ↔ ∃ m : Nat, 0 < m ∧ ∀ x, infiniteAt (atOrigin a m) x) ∧
    (d a = false ↔ ∀ m : Nat, 0 < m →
      (∀ x, finiteAt (atOrigin a m) x) ∧ ∃ x, ∀ t, (rounds (atOrigin a m) t).2 x = 0)

/-- The input includes the physical deposits. The first equivalence is
PC-90336. No precondition on the heights of the periodic table is used. -/
def PC90336 : Prop :=
  ∃ d : Request → Bool, Computable d ∧ ∀ z, 0 < z.1.1 → 0 < z.1.2.1 →
    (d z = true ↔ finiteAt (initial z) (0,0)) ∧
    (d z = true ↔ ∃ B : Nat, ∀ x t, (rounds (initial z) t).2 x ≤ B) ∧
    (d z = false ↔ ∀ x, infiniteAt (initial z) x)

/-- The complementary question at a supplied site, as in §9. -/
def Lupercio : Prop :=
  ∃ d : Request × Point → Bool, Computable d ∧ ∀ z, 0 < z.1.1.1 → 0 < z.1.1.2.1 →
    (d z = true ↔ infiniteAt (initial z.1) z.2)

end Arena.Questions
