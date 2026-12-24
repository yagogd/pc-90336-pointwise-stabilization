import Arena.FiniteMask
import Arena.AltTraceGlue

namespace Arena.Finite

def CoverLow (H : Signed) (xs : List (Site × Site)) (N : Nat) (rs : List (Site × Site)) (A : Nat) : Prop :=
  ∀ M : Int, ∃ R : Nat, ∀ x, R < radius x → H x ≤ M →
    (∃ e ∈ xs, Point.Cone e.1 e.2 N x) ∨ ∃ e ∈ rs, Alt.Trace.Lane e.1 e.2 A x

def CoverAll (xs : List (Site × Site)) (N : Nat) (ms : List Site) (r : Nat) : Prop :=
  ∀ x, (∃ e ∈ xs, Point.Cone e.1 e.2 N x) ∨ Exceptions ms r x

end Arena.Finite
