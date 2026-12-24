import Arena.TiltComplete
import Arena.AltSolveEffective
import Arena.Target

/-!
Levine's original problem on the two-dimensional square grid.
One primitive recursive function decides the existential mass problem
for every encoded periodic stable background. Legal words below refer to
individual topplings in the physical grid.
-/
namespace Arena

theorem levine_primrec : Primrec Alt.solve ∧ DecidesLevine Alt.solve :=
  ⟨Alt.solve_primrec,fun a => (Alt.solve_iff a).trans (wordExplosive_iff _).symm⟩

theorem levine : LevineProblem := ⟨Alt.solve,Alt.solve_computable,levine_primrec.2⟩

theorem levine_expanded :
    ∃ d : Input → Bool, Computable d ∧ ∀ a,
      (d a = true ↔ ∃ m : Nat, 0 < m ∧ ∀ x : Site, ∀ k : Nat,
        ∃ w, Legal (add (background a) O m) w ∧ k ≤ visits w x) :=
  target_expanded.mp levine

open Encodable in
theorem levine_machine :
    ∃ c : Nat.Partrec.Code, ∀ a : Input,
      ∃ r : Bool, (∃ t, Nat.Partrec.Code.evaln t c (encode a) = some (encode r)) ∧
        (∀ t y, Nat.Partrec.Code.evaln t c (encode a) = some y → y = encode r) ∧
        (r = true ↔ WordExplosive (background a)) :=
  solution_has_single_code levine

#print axioms Alt.solve_complete
#print axioms Alt.solve_iff
#print axioms levine_primrec
#print axioms levine
#print axioms levine_expanded
#print axioms levine_machine

end Arena
