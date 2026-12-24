import Arena.RunPins
import Arena.RunQuick

/-! Composition of the executable decisions. Screening can bypass a
search only by a proven exact answer. The finite prefix operates on the
raw periodic table alone, and retains the original physical deposits. -/
namespace Arena.Runtime
open Arena.Finite Arena.Torus

namespace Verifier

def classify (v : Verifier) (z : Query) : Bool :=
  match h : screen z.1 with
  | some false => true
  | some true => point z ((screen_point_iff _).mp h)
  | none =>
    if h' : Alt.solve z.1 = true then
      v.residual z ⟨h,(Alt.solve_iff z.1).mp h'⟩
    else true

theorem classify_iff (v : Verifier) (z : Query) :
    v.classify z = true ↔ Settles z := by
  unfold classify
  split
  · rename_i h
    exact iff_of_true rfl (all_lists z (fun ex =>
      Bool.false_ne_true ((screen_correct h).mpr ((wordExplosive_iff _).mpr ex))))
  · exact point_iff z _
  · split
    · exact v.residual_iff z _
    · rename_i h
      exact iff_of_true rfl (all_lists z (mt (Alt.solve_iff z.1).mpr h))

def stable (v : Verifier) (z : Query) : Bool :=
  match quick z with
  | some r => r
  | none => v.classify z

theorem stable_iff (v : Verifier) : DecidesPC background v.stable := by
  intro z
  unfold stable
  cases h : quick z with
  | some r => exact quick_iff h
  | none => exact v.classify_iff z

def rawDecision (v : Verifier) (z : Query) : Bool :=
  match reduce z.1 with
  | some a => v.stable (a,z.2)
  | none => false

theorem raw_correct (v : Verifier) : DecidesPC raw v.rawDecision := by
  intro z
  rw [pc_reduction]
  unfold rawDecision
  cases h : reduce z.1 with
  | none => simp
  | some a => simpa using v.stable_iff (a,z.2)

/-- The concrete program realizes the same total recursive Boolean
function as the certificate proof, without requiring the same search order. -/
theorem effective (v : Verifier) : Computable v.rawDecision := by
  obtain ⟨f,comp,ok⟩ := Arena.lupercio
  exact comp.of_eq (fun z => Bool.eq_iff_iff.mpr ((ok z).trans (v.raw_correct z).symm))

#print axioms raw_correct
#print axioms effective
end Verifier
end Arena.Runtime
