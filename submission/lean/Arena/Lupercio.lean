import Arena.PCProgress
import Arena.PinSound
import Arena.PinComplete
import Arena.FinitePolygonEffective
import Arena.FiniteMachine

/-! PC-90336. A finite list of deposits is part of the input. The output
is true for stabilization and false for infinite topplings. The machine
is uniform in both the raw periodic background and the list. -/
namespace Arena
open Arena.Finite Torus Slope

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000

theorem lupercio : PCProblem raw := by
  apply pc_of_polygon polygonNoTest_pr.to_comp
  · intro z hz w yes
    obtain ⟨D,d,u⟩ := setting_of_explosive (Nat.succ_pos _) (Nat.succ_pos _)
      (background_axial z.1.1) (background_stable z.1.1) hz.2
    exact PolygonNo.sound u ((polygonNoTest_iff z).mpr ⟨w,yes⟩)
  · intro z hz dim no
    obtain ⟨D,d,u⟩ := setting_of_explosive (Nat.succ_pos _) (Nat.succ_pos _)
      (background_axial z.1.1) (background_stable z.1.1) hz.2
    exact (polygonNoTest_iff z).mp (PolygonNo.complete u dim no)

theorem lupercio_stable : PCProblem background := pc_equiv.mp lupercio

theorem lupercio_expanded :
    ∃ d : Query → Bool, Computable d ∧ ∀ z,
      let b := deposit (raw z.1) z.2
      (d z = true ↔ ∀ x : Site, ∃ T : Nat, ∀ t ≥ T, count b t x = count b T x) ∧
      (d z = false ↔ ∀ x : Site, ∀ k : Nat, ∃ w, Legal b w ∧ k ≤ visits w x) := by
  obtain ⟨d,hd,correct⟩ := lupercio
  refine ⟨d,hd,fun z => ⟨?_,?_⟩⟩
  · rw [correct]
    exact ⟨fun h x => (pc_rounds_at _ x).mp h,fun h => (pc_rounds_at _ O).mpr (h O)⟩
  · rw [Bool.eq_false_iff,ne_eq,correct,not_not]
    exact (show InfiniteAt (deposit (raw z.1) z.2) O ↔ Explodes (deposit (raw z.1) z.2)
      from ⟨propagates,fun h => h O⟩).trans (wordExplodes_iff _).symm

open Encodable in
theorem lupercio_machine :
    ∃ c : Nat.Partrec.Code, ∀ z : Query,
      let b := deposit (raw z.1) z.2
      ∃ r : Bool, (∃ t, Nat.Partrec.Code.evaln t c (encode z) = some (encode r)) ∧
        (∀ t y, Nat.Partrec.Code.evaln t c (encode z) = some y → y = encode r) ∧
        (r = true ↔ ∃ B, ∀ x w, Legal b w → visits w x ≤ B) ∧
        (r = true ↔ ∃ B, ∀ x t, count b t x ≤ B) ∧
        (r = false ↔ ∀ x : Site, ∀ k : Nat, ∃ w, Legal b w ∧ k ≤ visits w x) ∧
        (∀ x : Site, r = true ↔ ¬ ∀ k : Nat, ∃ w, Legal b w ∧ k ≤ visits w x) ∧
        (∀ x : Site, r = true ↔ ∃ T : Nat, ∀ t ≥ T, count b t x = count b T x) ∧
        (∀ x : Site, r = true ↔ ∃ T : Nat, ∀ t ≥ T, state b t x ≤ 3) :=
  pc_machine_full lupercio

#print axioms PolygonNo.complete
#print axioms PolygonNo.sound
#print axioms polygonNoTest_pr
#print axioms lupercio
#print axioms lupercio_stable
#print axioms lupercio_expanded
#print axioms lupercio_machine
end Arena
