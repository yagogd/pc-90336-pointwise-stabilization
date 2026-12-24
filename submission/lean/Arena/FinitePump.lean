import Arena.FiniteGrow
import Arena.PointPump

/-! The two finite histories of a repeatable seed. Its translation
condition can be checked separately by signatures of the signed table. -/

namespace Arena.Finite

open Point

def fireAll (c : Signed) (A : Region) (P : List Site) (t : Nat) : Bool :=
  growAll c A (fun _ => true) P t

def pumpTest (c : Signed) (A : Region) (Y : Site) (r : Int) (v : Site)
    (P : List Site) (start step : Nat) : Bool :=
  decide (0 < projection Y v) && decide (0 < P.length) &&
    fireAll c A P start &&
    growAll c (fun x => decide (x ∈ P)) (fun x => decide (r ≤ projection Y x))
      (P.map (fun x => shift x v)) step

variable {c : Signed} {A : Region} {Y v : Site} {r : Int} {P : List Site}

theorem fireAll_iff (c : Signed) (A : Region) (P : List Site) :
    (∀ x ∈ P, Fire c (fun y => A y = true) x) ↔ ∃ t, fireAll c A P t = true := by
  simp only [Fire,fireAll,← growAll_iff]

theorem pumpTest_iff
    (period : ∀ x, r ≤ projection Y x → c x ≤ c (shift x v)) :
    Pump c (fun x => A x = true) Y r v P ↔
      ∃ start step, pumpTest c A Y r v P start step = true := by
  have move :
      (∀ x ∈ P, Grow c (fun y => y ∈ P) (fun y => r ≤ projection Y y) (shift x v)) ↔
        ∃ t, growAll c (fun x => decide (x ∈ P)) (fun x => decide (r ≤ projection Y x))
          (P.map (fun x => shift x v)) t = true := by
    rw [← growAll_iff]
    simp only [decide_eq_true_eq,List.forall_mem_map]
  have nonempty : (∃ x, x ∈ P) ↔ 0 < P.length := by cases P <;> simp
  simp only [pumpTest,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · intro pump
    obtain ⟨i,hi⟩ := (fireAll_iff _ _ _).mp pump.start
    obtain ⟨j,hj⟩ := move.mp pump.step
    exact ⟨i,j,⟨⟨pump.rise,nonempty.mp pump.nonempty⟩,hi⟩,hj⟩
  · rintro ⟨i,j,⟨⟨rise,ne⟩,hi⟩,hj⟩
    exact ⟨rise,period,(fireAll_iff _ _ _).mpr ⟨i,hi⟩,move.mpr ⟨j,hj⟩,nonempty.mpr ne⟩

end Arena.Finite
