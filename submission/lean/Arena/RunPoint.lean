import Arena.RunSearch
import Arena.FiniteResidual
import Arena.Levine

/-! The point case uses two finite witnesses: a periodic stabilizer with
a finite correction, or one observation beyond its uniform upper bound. -/
namespace Arena.Runtime
open Arena.Finite Arena.Torus

def Settles (z : Query) := ¬ InfiniteAt (deposit (background z.1) z.2) O

theorem pointPositive {z : Query} (h : pointTest z.1 = true) :
    Settles z ↔ ∃ w, patchYes z w = true := by
  unfold patchYes
  rw [patchTest_iff (background_axial z.1) (Nat.succ_pos _) (Nat.succ_pos _)]
  exact ⟨patch_of_representative (background_axial z.1) (Nat.succ_pos _) (Nat.succ_pos _)
    ((pointTest_spec _).mp h),HasPatch.survives⟩

theorem pointNegative {z : Query} (h : pointTest z.1 = true) :
    ¬ Settles z ↔ ∃ t, overshoot z (cap z.1) t = true := by
  constructor
  · intro hn
    obtain ⟨t,ht⟩ := Classical.byContradiction hn (cap z.1 + 1)
    exact ⟨t,decide_eq_true ht⟩
  · rintro ⟨t,ht⟩ yes
    have le := (pointTest_sound h).1.uniform _ (deposit_le (background z.1) z.2)
      (fun he => yes (he O)) O t
    exact Nat.not_lt_of_ge le (of_decide_eq_true ht)

def point (z : Query) (h : pointTest z.1 = true) : Bool :=
  race (patchYes z) (fun t => overshoot z (cap z.1) t) (pointPositive h) (pointNegative h)

theorem point_iff (z : Query) (h : pointTest z.1 = true) :
    point z h = true ↔ Settles z :=
  race_iff (pointPositive h) (pointNegative h)

theorem all_lists (z : Query) (h : ¬ Explosive (background z.1)) : Settles z :=
  fun inf => h ((explosive_iff_some_list _).mpr ⟨z.2,propagates inf⟩)

/-- Use the fast, incomplete screen before the finite exhaustive search. -/
def levine (a : Input) : Bool :=
  match screen a with
  | none => Alt.solve a
  | some r => r

theorem levine_iff (a : Input) : levine a = true ↔ Explosive (background a) := by
  unfold levine
  cases h : screen a with
  | some r => exact (screen_correct h).trans (wordExplosive_iff _)
  | none => exact Alt.solve_iff a

theorem levine_eq (a : Input) : levine a = Alt.solve a :=
  Bool.eq_iff_iff.mpr ((levine_iff a).trans (Alt.solve_iff a).symm)

theorem levine_primrec : Primrec levine ∧ DecidesLevine levine := by
  have eq : Alt.solve = levine := funext (fun a => (levine_eq a).symm)
  rw [← eq]
  exact Arena.levine_primrec

#print axioms point_iff
#print axioms levine_primrec
end Arena.Runtime
