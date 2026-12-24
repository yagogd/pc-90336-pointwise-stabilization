import Arena.RunPoint
import Arena.FinitePins

/-! Cheap verified exits. Even an unsuccessful trial with one parallel
batch has no bearing on the final answer. The general algorithm then runs. -/
namespace Arena.Runtime
open Arena.Finite Arena.Torus

def calm (z : Query) : Bool :=
  (sources z.2).all fun x => decide (deposit (background z.1) z.2 x ≤ 3)

theorem calm_iff (z : Query) : calm z = true ↔ Stable (deposit (background z.1) z.2) := by
  simp only [calm,List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro test x
    by_cases h : x ∈ sources z.2
    · exact test _ h
    · rw [away h]
      exact background_stable _ _
  · exact fun stable x _ => stable x

theorem calm_yes {z : Query} (h : calm z = true) : Settles z :=
  fun inf => no_explosion_iff.mpr ⟨_,stable_zero ((calm_iff z).mp h)⟩ (propagates inf)

def full (a : Input) : Bool :=
  (residuesBox (width a) (height a)).all fun x => decide (3 ≤ background a x)

theorem full_lower {a : Input} (h : full a = true) (x : Site) : 3 ≤ background a x := by
  simp only [full,List.all_eq_true,decide_eq_true_eq] at h
  have hp : 0 < width a := Nat.succ_pos _
  have hq : 0 < height a := Nat.succ_pos _
  have := h _ (repOf_mem hp hq x)
  rw [← (background_axial a).reduce hp hq x]
  exact this

theorem full_no {z : Query} (hi : full z.1 = true) (active : ¬ calm z = true) :
    ¬ Settles z := by
  intro settles
  let b := deposit (background z.1) z.2
  obtain ⟨u,hu⟩ := odometer_of_not_explodes (b:=b) (fun ex => settles (ex O))
  obtain ⟨x,hx⟩ := hu.has_zero
  have hop (y) (eq : u y = 0) : u (E y) = 0 ∧ u (W y) = 0 ∧ u (N y) = 0 ∧ u (S y) = 0 := by
    have low : 3 ≤ b y := Nat.le_trans (full_lower hi y) (deposit_le _ _ _)
    have h := hu.1 y
    unfold incoming at h
    omega
  apply active
  apply (calm_iff z).mpr
  intro y
  have eq := site_induction (fun t => u t = 0) hx hop y
  have h := hu.1 y
  change b y ≤ 3
  omega

def batch (z : Query) : Table :=
  (sources z.2).map fun x => (x,deposit (background z.1) z.2 x / 4)

theorem patch_yes {z : Query} {w : Table × Table} (h : patchYes z w = true) : Settles z := by
  exact ((patchTest_iff (background_axial z.1) (Nat.succ_pos _) (Nat.succ_pos _) z.2).mp
    ⟨w,h⟩).survives

def quick (z : Query) : Option Bool :=
  if calm z then some true else if full z.1 then some false
  else if patchYes z ([],batch z) then some true else none

theorem quick_iff {z : Query} {r : Bool} (hr : quick z = some r) : r = true ↔ Settles z := by
  unfold quick at hr
  split at hr
  · rename_i h
    cases hr
    exact iff_of_true rfl (calm_yes h)
  · rename_i h
    split at hr
    · rename_i a
      cases hr
      exact iff_of_false (by decide) (full_no a h)
    split at hr
    · rename_i a
      cases hr
      exact iff_of_true rfl (patch_yes a)
    · contradiction

#print axioms quick_iff
end Arena.Runtime
