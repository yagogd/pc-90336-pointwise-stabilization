import Arena.FiniteMaskNo
import Arena.FiniteMaskRejectEffective

namespace Arena.Finite

variable {α : Type} [Primcodable α] {ns ms : α → List Site}
  {p q D r : α → Nat} {c : α → Signed} {A B E : α → Region}

theorem confinedTest_pr (hn : Primrec ns) (hp : Primrec p) (hq : Primrec q)
    (hd : Primrec D) (ha : Primrec₂ A) (hm : Primrec ms) (hr : Primrec r) :
    Primrec (fun z => confinedTest (ns z) (p z) (q z) (D z) (A z) (ms z) (r z)) := by
  unfold confinedTest
  apply atlasAll_pr (Mask.basis_pr.comp hn hm) hp hq (Mask.depth_pr.comp hd hr)
  exact Primrec.or.comp (Primrec.not.comp ha) (Mask.exceptionsTest_pr hm hr)

theorem noChangeTest_pr {w : α → RejectCode}
    (hn : Primrec ns) (hp : Primrec p) (hq : Primrec q)
    (hd : Primrec D) (hc : Primrec₂ c) (ha : Primrec₂ A) (hb : Primrec₂ B)
    (he : Primrec₂ E) (hm : Primrec ms) (hr : Primrec r) (hw : Primrec w) :
    Primrec (fun z => noChangeTest (ns z) (p z) (q z) (D z)
      (c z) (A z) (B z) (E z) (ms z) (r z) (w z)) :=
  Primrec.and.comp (Primrec.and.comp (confinedTest_pr hn hp hq hd ha hm hr)
    (confinedTest_pr hn hp hq hd he hm hr))
      (rejectTest_pr hn hp hq hd hc ha hb he hm hr hw)

#print axioms noChangeTest_sound
#print axioms noChangeTest_complete
#print axioms noChangeTest_pr

end Arena.Finite
