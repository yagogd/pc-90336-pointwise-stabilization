import Arena.TiltTemplate
import Arena.TiltTrace
import Arena.AltGrid

/-! Face data, the precise drop hypothesis, cylinder rates and the
rational obstructions used in place of automata on doubly infinite words.
The vectors t and s are indices in the rectangular period lattice. -/
namespace Arena.Alt
open Arena.Slope

structure Face where
  p : Nat
  q : Nat
  hp : 0 < p
  hq : 0 < q
  t : Site
  s : Site
  orientation : determinant t s = 1
  m : Int
  nonneg : 0 ≤ m
  lo : Int
  hi : Int
  proper : lo < hi

namespace Face
variable (f : Face)

def Z (x : Site) := determinant (Slope.cell f.p f.q x) f.s
def Y (x : Site) := determinant f.t (Slope.cell f.p f.q x)
def T := lattice f.p f.q f.t
def S' := lattice f.p f.q f.s

/-- Finite windows in the transverse coordinate. No passage to an
infinite word has been built into this assumption. -/
def Falls (b : Field) (D C κ : Nat) : Prop :=
  0 < κ ∧ ∀ (W : Nat) (M₀ : Int), ∃ (h : Signed) (M : Int),
    Physical b h ∧ SlopeBound h D ∧ (∃ L, ∀ x, L ≤ h x) ∧ h O = 0 ∧ M₀ ≤ M ∧
    (∃ j : Int, 0 ≤ j ∧ h (times j f.T) - f.m*j = M) ∧
    ∀ x, 0 ≤ f.Z x → (f.Y x).natAbs ≤ W →
      (κ : Int)*(h x - f.m*f.Z x - M) ≤
        (κ : Int)*(max (f.lo*f.Y x) (f.hi*f.Y x) + C) - ↑(f.Y x).natAbs

/-- Uniform slope bounds on the physical cylinder with a *specified*
common denominator. Only used on zero-cost faces. -/
structure Rates (b : Field) (D : Nat) where
  den : Int
  left : Int
  right : Int
  den_pos : 0 < den
  c₀ : left ≤ 0
  c₁ : 0 ≤ right
  bound : f.m = 0 → ∃ B : Nat, ∀ G, Physical b G → Cyl f.T G → SlopeBound G D →
    ∀ x j, 0 ≤ j →
      left*j - B ≤ den*(G (shift x (times j f.S')) - G x) ∧
      den*(G (shift x (times j f.S')) - G x) ≤ right*j + B

def BandLocal (b : Field) (g : Signed) : Prop :=
  ∀ r : Nat, ∃ h, Physical b h ∧ Cyl f.T h ∧
    ∀ x, (f.Y x).natAbs ≤ r → h x = g x

def Perturb (b : Field) (F : Signed) (k : Int) (required : Site → Prop) (sign : Int) : Prop :=
  ∃ (l : Template) (u : Site) (d : Int),
    TPeriodic f.p f.q l ∧ (∀ x, required x → ValidAt b l x) ∧ Fits l k F ∧
    0 < d ∧ Member f.p f.q l u d ∧ 0 < sign * (dot u f.t - d*f.m)

def ceil (k a : Int) := -((-a)/k)

def Special {b : Field} {D : Nat} (c : f.Rates b D) (v : Site) (k : Int) : Prop :=
  f.m = 0 ∧ (dot v f.s = 0 ∨
    (k*c.left < c.den*dot v f.s ∧ c.den*dot v f.s < k*c.right))

def Shadow {b : Field} {D : Nat} (c : f.Rates b D) (v : Site) (F : Signed) (k : Int) : Prop :=
  f.m = 0 ∧ k = c.den ∧ (dot v f.s = c.left ∨ dot v f.s = c.right) ∧
    ∃ G, Affine f.p f.q v G ∧ (∀ x, G x ≤ F x) ∧ (∃ x, G x = F x) ∧
      f.BandLocal b (fun x => ceil k (G x)) ∧
      f.Perturb b F k (fun x => G x < F x) (-1)

/-- A violating certificate on the original period lattice. A marked
shadow can only be necessary at a nonzero endpoint of cylinder rates. -/
def Violation {b : Field} {D : Nat} (c : f.Rates b D) : Prop :=
  ∃ (v : Site) (F : Signed) (k : Int),
    0 < k ∧ Affine f.p f.q v F ∧ dot v f.t = k*f.m ∧
    k*f.lo < dot v f.s ∧ dot v f.s < k*f.hi ∧
    f.Perturb b F k (fun _ => True) 1 ∧
    (f.Special c v k ∨ f.Perturb b F k (fun _ => True) (-1) ∨ f.Shadow c v F k)

end Face
end Arena.Alt
