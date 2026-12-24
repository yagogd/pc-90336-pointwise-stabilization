import Arena.FiniteMaskTest
import Arena.PinLocalBurn

/-! Relaxation outside a union of strips. The final masks may change
in both directions. The choices A, B and E need no consistency promise. -/

namespace Arena.Finite

open Point

abbrev asSet (U : Region) : Site → Prop := fun x => U x = true

def forbidden (A B E : Region) : Region :=
  fun x => A x || !(B x || E x)

def relaxedTable (c : Signed) (ms : List Site) (r : Nat) : Signed :=
  fun x => bif Mask.exceptionsTest ms r x then c x else -1

def relaxTest (ns : List Site) (p q D : Nat) (c : Signed)
    (A B E : Region) (ms : List Site) (r : Nat) : Bool :=
  maskChangeTest (Mask.basis ns ms) p q (Mask.depth D r)
    (relaxedTable c ms r) (forbidden A B E) B ms r

variable {ns ms : List Site} {p q D r : Nat} {c : Signed}
  {A B E : Region} {x : Site} {T : Site → Prop}

theorem forbidden_iff : forbidden A B E x ≠ true ↔ A x ≠ true ∧ (B x = true ∨ E x = true) := by
  cases a : A x <;> cases b : B x <;> cases e : E x <;> simp [forbidden,a,b,e]

theorem forbidden_uniform (ha : Uniform ns p q D A)
    (hb : Uniform ns p q D B) (he : Uniform ns p q D E) :
    Uniform ns p q D (forbidden A B E) := by
  intro x y h
  simp only [forbidden,ha x y h,hb x y h,he x y h]

theorem relaxedTable_uniform (hc : Uniform ns p q D c) :
    Uniform (Mask.basis ns ms) p q (Mask.depth D r) (relaxedTable c ms r) := by
  intro x y same
  have eq : Mask.exceptionsTest ms r x = Mask.exceptionsTest ms r y := by
    apply Bool.eq_iff_iff.mpr
    rw [Mask.exceptionsTest_iff,Mask.exceptionsTest_iff]
    exact Mask.same_exceptions same (by unfold Mask.depth; omega)
  simp only [relaxedTable,eq,hc x y (same.weaken Mask.basis_left (by unfold Mask.depth; omega))]

theorem relaxed_quota : SQuota (relaxedTable c ms r) T x ↔ (Exceptions ms r x → SQuota c T x) := by
  by_cases hx : Exceptions ms r x
  · have eq : relaxedTable c ms r x = c x := by
      simp only [relaxedTable,Mask.exceptionsTest_iff.mpr hx,Bool.cond_true]
    simp only [SQuota,eq,hx,true_implies]
  · have eq : Mask.exceptionsTest ms r x = false :=
      Bool.eq_false_iff.mpr (mt Mask.exceptionsTest_iff.mp hx)
    exact ⟨fun _ h => False.elim (hx h),fun _ => Exterior.trivial_quota
      (by simp only [relaxedTable,eq,Bool.cond_false,Int.le_refl]) T⟩

theorem relaxed_iff :
    MaskChange (relaxedTable c ms r) (forbidden A B E) B ms r ↔
      Exterior.Relax c (asSet A) (asSet B) (asSet E) (Exceptions ms r) := by
  constructor
  · rintro ⟨T,mark,good,fixed,R,far⟩
    exact ⟨T,mark,⟨fun x hx => forbidden_iff.mp (good x hx).1,
      R,fun x big => (far x big).mp⟩,⟨R,far⟩,fixed,
      fun x hx => relaxed_quota.mp (good x hx).2⟩
  · rintro ⟨T,mark,leg,far,fixed,pay⟩
    exact ⟨T,mark,fun x hx =>
      ⟨forbidden_iff.mpr (leg.1 x hx),relaxed_quota.mpr (pay x hx)⟩,fixed,far⟩

theorem relaxTest_iff (hp : 0 < p) (hq : 0 < q)
    (hc : Uniform ns p q D c) (ha : Uniform ns p q D A)
    (hb : Uniform ns p q D B) (he : Uniform ns p q D E) :
    relaxTest ns p q D c A B E ms r = true ↔
      Exterior.Relax c (asSet A) (asSet B) (asSet E) (Exceptions ms r) := by
  have le : D ≤ Mask.depth D r := by unfold Mask.depth; omega
  unfold relaxTest
  rw [maskChangeTest_iff hp hq (relaxedTable_uniform hc)
    ((forbidden_uniform ha hb he).enlarge Mask.basis_left le)
    (hb.enlarge Mask.basis_left le)]
  exact relaxed_iff

end Arena.Finite
