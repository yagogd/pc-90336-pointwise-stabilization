import Arena.PointTubeZero
import Arena.FiniteShapeCode
import Arena.FinitePinsOracle

/-!
A rejected pin assignment in the one-dimensional slope case. The first
escape permits adding the remote half-plane as seeds for the second
escape, after which only a finite-width strip remains to check.
-/
namespace Arena.Point

open Arena.Slope

def stripCap (p q r : Nat) (Y : Site) := r + 1 + armBudget p q Y

structure EndTest (c : Signed) (V : List Site) (X Y : Site) (p q r : Nat) (b : Field) : Prop where
  stable : Stable b
  per : Axial b p q
  tail : ∀ x, (r:Int) ≤ projection Y x → c x = b x
  check : SidePolar b Y ∨ ((∃ a : Nat, 0 < a ∧ times a Y ∈ V) ∧
    (¬ ReverseOffer b p q X Y false) ∧ (¬ ReverseOffer b p q (neg X) Y false))

def StripReady (c : Signed) (A : Site → Prop) (V : List Site) : Prop :=
  ∃ (X Y : Site) (p q r : Nat) (b₁ b₂ : Field),
    0 < p ∧ 0 < q ∧ determinant X Y ≠ 0 ∧ (∀ x, A x → (projection Y x).natAbs ≤ r) ∧
    EndTest c V X Y p q r b₁ ∧ EndTest c V X (neg Y) p q r b₂ ∧ Shoots c A Y ∧
    Shoots c (fun x => A x ∨ (stripCap p q r Y : Int) < projection Y x) (neg Y) ∧
    ∃ R v w P Q, CoverStrip c A X Y (stripCap p q r Y) R v w P Q

def saturated (xs : List (Site × Nat)) (a : Field) (h : Signed) (x : Site) : Prop :=
  x ∈ Finite.sources xs ∧ h x = a x

def StripNo (b : Field) (xs : List (Site × Nat)) (a : Field) : Prop :=
  ∃ V k h, Finite.Shape V k h ∧ Finite.Capped (Finite.sources xs) a h ∧
    ¬ Finite.SourcePass b xs a h ∧ StripReady (res b h) (saturated xs a h) V

end Arena.Point
