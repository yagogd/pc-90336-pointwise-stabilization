import Arena.FiniteConeShot
import Arena.FiniteStripEffective

namespace Arena.Finite

open Point

variable {α : Type} [Primcodable α] {ns P : α → List Site} {p q D : α → Nat}
  {c : α → Signed} {A : α → Region} {X Y : α → Site} {r M : α → Int}

theorem coneTable_pr (hc : Primrec₂ c) (hX : Primrec X) (hY : Primrec Y) (hr : Primrec r) :
    Primrec₂ (fun z => coneTable (c z) (X z) (Y z) (r z)) :=
  Primrec.ite ((lt_pr.comp (hr.comp Primrec.fst)
    (projection_pr.comp (hX.comp Primrec.fst) Primrec.snd)).and
    (lt_pr.comp (hr.comp Primrec.fst)
      (projection_pr.comp (hY.comp Primrec.fst) Primrec.snd))) hc (Primrec.const (-1))

theorem insideCorner_pr (hX : Primrec X) (hY : Primrec Y) (hr : Primrec r) (hM : Primrec M)
    (hP : Primrec P) :
    Primrec (fun z => insideCorner (X z) (Y z) (r z) (M z) (P z)) := by
  have x : Primrec₂ (fun z => projection (X z)) :=
    projection_pr.comp (hX.comp Primrec.fst) Primrec.snd
  have y : Primrec₂ (fun z => projection (Y z)) :=
    projection_pr.comp (hY.comp Primrec.fst) Primrec.snd
  exact Primrec.list_all hP ((lt_pr.comp (hr.comp Primrec.fst) x).and
    ((le_pr.comp x (hM.comp Primrec.fst)).and ((lt_pr.comp (hr.comp Primrec.fst) y).and
      (le_pr.comp y (hM.comp Primrec.fst))))).decide

theorem coneShotTest_pr {w : α → ConeShotCode}
    (hn : Primrec ns) (hp : Primrec p) (hq : Primrec q) (hd : Primrec D)
    (hc : Primrec₂ c) (ha : Primrec₂ A) (hX : Primrec X) (hY : Primrec Y)
    (hr : Primrec r) (hM : Primrec M) (hw : Primrec w) :
    Primrec (fun z => coneShotTest (ns z) (p z) (q z) (D z) (c z) (A z)
      (X z) (Y z) (r z) (M z) (w z)) := by
  have hP := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hw)))
  have seed : Primrec₂ (fun z x => decide (x ∈ (w z).2.2.2.1)) :=
    (mem_pr.comp Primrec.snd (hP.comp Primrec.fst)).decide
  have shoot := shootTest_pr (Primrec.list_cons.comp hX (Primrec.list_cons.comp hY hn)) hp hq
    (Primrec.succ.comp (Primrec.nat_add.comp hd (abs_pr.comp hr)))
    (coneTable_pr hc hX hY hr) seed
    hX (Primrec.snd.comp hw)
  exact Primrec.and.comp (Primrec.and.comp (fireAll_pr hc ha hP (Primrec.fst.comp hw))
    (insideCorner_pr hX hY hr hM hP)) shoot

end Arena.Finite
