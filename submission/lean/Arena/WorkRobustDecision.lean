import Arena.WorkRobust
import Arena.FiniteVertexEffective
import Arena.Runtime
import Arena.PaperInput

/-! Primitive-recursive decision of robustness for stable tables,
on the same periods and with the same physical incidence convention. -/

namespace Arena.Work
open Arena.Finite

def direction (a : Input) : Bool :=
  directionTest (background a) (width a) (height a) O O true true

theorem direction_pr : Primrec direction :=
  directionTest_pr background_pr width_pr height_pr
    (Primrec.const O) (Primrec.const O) (Primrec.const true) (Primrec.const true)

theorem direction_iff_open (a : Input) :
    direction a = true ↔ OpenDirection (background a) := by
  rw [direction,directionTest_iff (background_axial a) (background_stable a)
    (Nat.succ_pos _) (Nat.succ_pos _)]
  constructor
  · rintro ⟨u,h⟩
    exact ⟨u,h.ne,h.polar⟩
  · rintro ⟨u,ne,h⟩
    exact ⟨u,ne,by simp [projection,O],by simp [projection,O],h,by simp,by simp⟩

def robust (a : Input) : Bool := !Runtime.levine a && !direction a

theorem robust_pr : Primrec robust :=
  Primrec.and.comp (Primrec.not.comp Runtime.levine_primrec.1) (Primrec.not.comp direction_pr)

theorem robust_correct (a : Input) : robust a = true ↔ Robust (background a) := by
  rw [robust,Bool.and_eq_true,Bool.not_eq_true',Bool.not_eq_true',Bool.eq_false_iff,
    Bool.eq_false_iff,ne_eq,ne_eq,Runtime.levine_iff,direction_iff_open,
    robust_iff (background_axial a) (background_stable a) (Nat.succ_pos _) (Nat.succ_pos _)]

end Arena.Work

namespace Arena.Questions
open Torus

def decideRobust (a : Rectangle) := Work.robust (indexTable a)

theorem decideRobust_pr : Primrec decideRobust := Work.robust_pr.comp indexTable_pr

theorem robust_correct (a : Rectangle) (hp : 0 < a.1) (hq : 0 < a.2.1)
    (hs : ∀ x, tiled a x ≤ 3) :
    (decideRobust a = true ↔ ∀ m : Nat, 0 < m →
      ∃ K : Nat, ∀ w, Legal (atOrigin a m) w → w.length ≤ K) ∧
    (decideRobust a = true ↔ ∀ xs : List (Point × Nat),
      ∃ K : Nat, ∀ w, Legal (initial (a,xs)) w → w.length ≤ K) := by
  have per := background_axial (indexTable a)
  have st := background_stable (indexTable a)
  rw [stable_eq a hp hq hs] at per st
  rw [decideRobust,Work.robust_correct,stable_eq a hp hq hs]
  refine ⟨Iff.rfl,?_⟩
  rw [Work.robust_lists per st (Nat.succ_pos _) (Nat.succ_pos _)]
  apply forall_congr'
  intro xs
  have eq : deposit (tiled a) xs = initial (a,xs) := funext (deposit_sum (tiled a) xs)
  rw [eq]
  exact Iff.rfl

#print axioms decideRobust_pr
#print axioms robust_correct
end Arena.Questions
