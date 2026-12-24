import Arena.PointInner
import Arena.AltTraceFlat

/-! A polygon rejection certificate has common exterior data, a possible
obstruction to a free phase, and a response to each admissible selection
of wall, sector and ray masks. -/

namespace Arena.Finite

open Pinned

def Gate (b : Field) (p q : Nat) (cs : List Alt.Trace.RayCode) (L : List Panel) : Prop :=
  (cs = [] ∧ ∀ e ∈ L, e.wall = false) ∨ ∃ i, Alt.Trace.flatTest b p q i = true

def PolygonNo (b : Field) (p q : Nat) (xs : Table) (a : Field) : Prop :=
  ∃ V t N cs A ns P Q D L ms r B,
    Setup b p q xs a V (p*q) (shapeRead V (p*q) t) N cs A ns P Q D L ms r ∧
    Gate b p q cs L ∧
    Inner b p q xs a V (p*q) t N cs A ns P Q D L ms r B

end Arena.Finite
