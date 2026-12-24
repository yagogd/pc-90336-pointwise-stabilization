import Arena.FiniteMaskNo
import Arena.FinitePinsTest
import Arena.PinQuota

/-! Reject changes against an arbitrary uniformly coded mask. In the
common refinement, singleton signatures for all sources use their actual
radius. The soundness proof thus needs no promise on the width of the
exceptional region. -/

namespace Arena.Finite

open Slope

variable {b a : Field} {p q k P Q D r : Nat} {xs : List (Site × Nat)}
  {ns ms V : List Site} {t : ShapeCode} {B : Region} {w : RejectCode} {H : Signed}

theorem asSet_saturated :
    asSet (saturatedRead xs a H) = Pinned.Locked xs a H := saturatedRead_eq

theorem asSet_exceptions : asSet (Mask.exceptionsTest ms r) = Exceptions ms r := by
  funext x
  exact propext Mask.exceptionsTest_iff

theorem uniform_saturated (h : sourceRadius xs < D) :
    Uniform (Mask.basis ns ms) P Q D (saturatedRead xs a H) := by
  intro x y he
  by_cases hx : x ∈ sources xs
  · rw [Mask.same_small he (Nat.lt_of_le_of_lt (sources_bound hx) h)]
  by_cases hy : y ∈ sources xs
  · rw [Mask.same_small he.symm (Nat.lt_of_le_of_lt (sources_bound hy) h)]
  simp [saturatedRead,hx,hy]

theorem uniform_exceptions (h : r < D) :
    Uniform (Mask.basis ns ms) P Q D (Mask.exceptionsTest ms r) := by
  intro x y he
  apply Bool.eq_iff_iff.mpr
  rw [Mask.exceptionsTest_iff,Mask.exceptionsTest_iff]
  exact Mask.same_exceptions he h

def finalN (V : List Site) (t : ShapeCode) (ns ms : List Site) :=
  Mask.basis (shapeN V t ++ ns) ms

def finalD (V : List Site) (t : ShapeCode) (D : Nat) (xs : List (Site × Nat)) (r : Nat) :=
  shapeD V t + D + sourceRadius xs + r + 1

def finalTest (b : Field) (p q : Nat) (xs : List (Site × Nat)) (a : Field)
    (V : List Site) (k : Nat) (t : ShapeCode) (ns : List Site)
    (P Q D : Nat) (B : Region) (ms : List Site) (r : Nat) (w : RejectCode) : Bool :=
  let H := shapeRead V k t
  noChangeTest (finalN V t ns ms) (shapeP p k t * P) (shapeQ q k t * Q)
    (finalD V t D xs r) (res b H) (saturatedRead xs a H) B (Mask.exceptionsTest ms r) ms r w

private theorem final_uniform (hp : 0 < p) (hq : 0 < q) (hk : 0 < k)
    (per : Axial b p q) (hP : 0 < P) (hQ : 0 < Q) (hu : Uniform ns P Q D B)
    (xs : List (Site × Nat)) (a : Field) (V : List Site) (t : ShapeCode)
    (ms : List Site) (r : Nat) :
    let U := fun {γ : Type} => @Uniform γ (finalN V t ns ms) (shapeP p k t * P)
      (shapeQ q k t * Q) (finalD V t D xs r)
    U (res b (shapeRead V k t)) ∧ U (saturatedRead xs a (shapeRead V k t)) ∧ U B ∧
      U (Mask.exceptionsTest ms r) := by
  have pp := Nat.mul_pos (shapeP_pos hp hk t) hP
  have qq := Nat.mul_pos (shapeQ_pos hq hk t) hQ
  have hc := shapeRead_uniform hp hq hk per V t
  refine ⟨?_,uniform_saturated (by unfold finalD; omega),?_,
    uniform_exceptions (by unfold finalD; omega)⟩
  · apply (hc.period pp qq (Nat.dvd_mul_right ..) (Nat.dvd_mul_right ..)).enlarge
    · exact fun _ h => Mask.basis_left (List.mem_append_left _ h)
    · unfold finalD; omega
  · apply (hu.period pp qq (Nat.dvd_mul_left ..) (Nat.dvd_mul_left ..)).enlarge
    · exact fun _ h => Mask.basis_left (List.mem_append_right _ h)
    · unfold finalD; omega

theorem finalTest_sound (hp : 0 < p) (hq : 0 < q) (hk : 0 < k)
    (per : Axial b p q) (hP : 0 < P) (hQ : 0 < Q) (hu : Uniform ns P Q D B)
    (yes : finalTest b p q xs a V k t ns P Q D B ms r w = true) :
    ¬ Exterior.Change (res b (shapeRead V k t)) (Pinned.Locked xs a (shapeRead V k t))
        (asSet B) (Exceptions ms r) := by
  obtain ⟨hc,ha,hb,he⟩ := final_uniform hp hq hk per hP hQ hu xs a V t ms r
  rw [← asSet_saturated,← asSet_exceptions]
  exact noChangeTest_sound (Nat.mul_pos (shapeP_pos hp hk t) hP)
    (Nat.mul_pos (shapeQ_pos hq hk t) hQ) hc ha hb he yes

theorem finalTest_complete (hp : 0 < p) (hq : 0 < q) (hk : 0 < k)
    (per : Axial b p q) (hP : 0 < P) (hQ : 0 < Q) (hu : Uniform ns P Q D B)
    (pins : ∀ x ∈ sources xs, radius x ≤ r)
    (tail : Exterior.ValidTail (res b (shapeRead V k t)) (asSet B))
    (fan : Exterior.Chambers (res b (shapeRead V k t))
      (Pinned.Locked xs a (shapeRead V k t)) (asSet B) ms r)
    (no : ¬ Exterior.Change (res b (shapeRead V k t))
      (Pinned.Locked xs a (shapeRead V k t)) (asSet B) (Exceptions ms r)) :
    ∃ w, finalTest b p q xs a V k t ns P Q D B ms r w = true := by
  obtain ⟨hc,ha,hb,he⟩ := final_uniform hp hq hk per hP hQ hu xs a V t ms r
  rw [← asSet_saturated] at fan no
  rw [← asSet_exceptions] at no
  refine noChangeTest_complete (Nat.mul_pos (shapeP_pos hp hk t) hP)
    (Nat.mul_pos (shapeQ_pos hq hk t) hQ) hc ha hb he ?_
    (fun _ h => Mask.exceptionsTest_iff.mp h) tail fan no
  intro x h
  exact .inl (pins x (of_decide_eq_true h).1)

end Arena.Finite
