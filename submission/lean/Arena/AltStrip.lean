import Arena.PointCross
import Arena.FortSearch

/-! Local statement of half-strip propagation. No finite seed or global
choice of moves is implicit in this interface. -/
namespace Arena.Alt

def HalfStrip (B : Nat) (X Y x z : Site) : Prop :=
  -(B : Int) ≤ projection X z - projection X x ∧
  -(B : Int) ≤ projection Y z - projection Y x ∧
  projection Y z - projection Y x ≤ B

open scoped Classical in
def Escape (b : Field) (B : Nat) (X Y x : Site) : Prop :=
  ∀ P : Site → Prop, P x →
    (∀ z, P z → HalfStrip B X Y x z →
      b z + incoming (fun v => if P v then 0 else 1) z ≤ 3) →
    ∀ K : Int, ∃ z, P z ∧ HalfStrip B X Y x z ∧ K ≤ projection X z - projection X x

def Strip (b : Field) (p q : Nat) (X Y : Site) : Prop :=
  ∃ (A : Site → Prop) (B : Nat), (∃ i, A i) ∧ Point.Periodic A p q ∧
    ∀ x, A x → Escape b B X Y x

def StripAll (b : Field) (X Y : Site) : Prop := ∃ B, ∀ x, Escape b B X Y x

end Arena.Alt
