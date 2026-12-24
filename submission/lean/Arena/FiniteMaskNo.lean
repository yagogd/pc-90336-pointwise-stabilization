import Arena.FiniteMaskReject

/-! Reject changes with unrestricted finite drops of mandatory bits.
The support tests of both A and E are explicit. Tail validity and chamber
data are used only to prove completeness, never as an acceptance oracle. -/

namespace Arena.Finite

def confinedTest (ns : List Site) (p q D : Nat) (A : Region)
    (ms : List Site) (r : Nat) : Bool :=
  atlasAll (Mask.basis ns ms) p q (Mask.depth D r)
    (fun x => !(A x) || Mask.exceptionsTest ms r x)

def noChangeTest (ns : List Site) (p q D : Nat) (c : Signed)
    (A B E : Region) (ms : List Site) (r : Nat) (w : RejectCode) : Bool :=
  confinedTest ns p q D A ms r && confinedTest ns p q D E ms r &&
    rejectTest ns p q D c A B E ms r w

variable {ns ms : List Site} {p q D r : Nat} {c : Signed} {A B E : Region} {w : RejectCode}

theorem confinedTest_iff (hp : 0 < p) (hq : 0 < q) (ha : Uniform ns p q D A) :
    confinedTest ns p q D A ms r = true ↔ ∀ x, A x = true → Exceptions ms r x := by
  have inv : Uniform (Mask.basis ns ms) p q (Mask.depth D r)
      (fun x => !(A x) || Mask.exceptionsTest ms r x) := by
    intro x y he
    have old := he.weaken (ms:=ns) (d:=D) Mask.basis_left (by unfold Mask.depth; omega)
    have eq : Mask.exceptionsTest ms r x = Mask.exceptionsTest ms r y := by
      apply Bool.eq_iff_iff.mpr
      rw [Mask.exceptionsTest_iff,Mask.exceptionsTest_iff]
      exact Mask.same_exceptions he (by unfold Mask.depth; omega)
    simp only [ha x y old,eq]
  rw [confinedTest,uniform_test inv hp hq]
  apply forall_congr'
  intro x
  cases A x <;> simp [Mask.exceptionsTest_iff]

theorem noChangeTest_sound (hp : 0 < p) (hq : 0 < q)
    (hc : Uniform ns p q D c) (ha : Uniform ns p q D A)
    (hb : Uniform ns p q D B) (he : Uniform ns p q D E)
    (yes : noChangeTest ns p q D c A B E ms r w = true) :
    ¬ Exterior.Change c (asSet A) (asSet B) (asSet E) := by
  simp only [noChangeTest,Bool.and_eq_true,confinedTest_iff hp hq ha,
    confinedTest_iff hp hq he] at yes
  obtain ⟨⟨pins,sub⟩,ok⟩ := yes
  exact ((rejectTest_iff hp hq hc ha hb he sub).mpr ⟨w,ok⟩).sound pins sub

theorem noChangeTest_complete (hp : 0 < p) (hq : 0 < q)
    (hc : Uniform ns p q D c) (ha : Uniform ns p q D A)
    (hb : Uniform ns p q D B) (he : Uniform ns p q D E)
    (pins : ∀ x, A x = true → Exceptions ms r x) (sub : ∀ x, E x = true → Exceptions ms r x)
    (tail : Exterior.ValidTail c (asSet B))
    (fan : Exterior.Chambers c (asSet A) (asSet B) ms r)
    (no : ¬ Exterior.Change c (asSet A) (asSet B) (asSet E)) :
    ∃ w, noChangeTest ns p q D c A B E ms r w = true := by
  obtain ⟨w,ok⟩ := (rejectTest_iff hp hq hc ha hb he sub).mp
    (Exterior.Reject.complete sub tail fan no)
  exact ⟨w,Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨(confinedTest_iff hp hq ha).mpr pins,(confinedTest_iff hp hq he).mpr sub⟩,ok⟩⟩

end Arena.Finite
