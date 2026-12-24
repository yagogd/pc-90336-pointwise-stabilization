import Arena.AltSolve
import Arena.AltSolveBounds
import Arena.AltCheckEffective
import Arena.FiniteVertexEffective
import Arena.PointScanEffective
import Arena.FiniteScreen

/-! Primitive recursion for the three exhaustive finite branches. -/
namespace Arena.Alt
open Arena.Point Arena.Finite Arena.Slope

variable {α : Type} [Primcodable α] {b : α → Field} {f g : α → Face} {v : α → Site}
    {hi d : α → Bool} {p q R D : α → Nat}

theorem axisOK_pr (hb : Primrec₂ b) (hf : FacePR f) (hhi : Primrec hi) (hd : Primrec d) :
    Primrec (fun z => axisOK (b z) (f z) (hi z) (d z)) := by
  unfold axisOK
  apply Primrec.ite (Primrec.eq.comp hd (Primrec.const true)) (Face.doubleTest_pr hf hb hhi)
  apply Primrec.and.comp (Primrec.eq.comp hf.m (Primrec.const 0)).decide
  exact Primrec.ite (Primrec.eq.comp hhi (Primrec.const true))
    (lt_pr.comp (Primrec.const 0) hf.hi).decide (lt_pr.comp hf.lo (Primrec.const 0)).decide

theorem eitherBit_pr {P : α → Bool → Bool}
    (h : ∀ i, Primrec (fun z => P z i)) : Primrec (fun z => eitherBit (P z)) :=
  Primrec.or.comp (h false) (h true)

theorem pairOK_pr (hb : Primrec₂ b) (hf : FacePR f) (hg : FacePR g) (hv : Primrec v)
    (hhi : Primrec hi) : Primrec (fun z => pairOK (b z) (f z) (g z) (v z) (hi z)) := by
  have hn := Primrec.not.comp hhi
  have hX := faceAxis_pr hg hn
  have hY := faceAxis_pr hf hhi
  unfold pairOK
  dsimp only
  apply Primrec.ite (Primrec.eq.comp hv (Primrec.const O)) (coneZeroTest_pr hb hf.p hf.q hX hY)
  apply eitherBit_pr
  intro dx
  apply Primrec.and.comp (axisOK_pr hb hf hhi (Primrec.const dx))
  apply eitherBit_pr
  intro dy
  exact Primrec.and.comp (axisOK_pr hb hg hn (Primrec.const dy))
    (pairVertexTest_pr hb hf.p hf.q hv hX hY (Primrec.const dx) (Primrec.const dy))

theorem sideOK_pr (hb : Primrec₂ b) (hf : FacePR f) (hhi : Primrec hi) :
    Primrec (fun z => sideOK (b z) (f z) (hi z)) := by
  have hv := segSlope_pr hf hhi
  have hY := faceAxis_pr hf hhi
  unfold sideOK
  exact Primrec.ite (Primrec.eq.comp hv (Primrec.const O))
    (sideZeroTest_pr hb hf.p hf.q hY)
    (sideVertexTest_pr hb hf.p hf.q hv (axisZ_pr hf) hY)

theorem checkedFamily (hb : Primrec₂ b) (hD : Primrec D) :
    FaceFamily (fun z f => f.faceTest (b z) (D z)) :=
  fun hs hf => Face.faceTest_pr hf (Finite.pull hb hs) (hD.comp hs)

theorem polygonOK_pr (hb : Primrec₂ b) (hp : Primrec p) (hq : Primrec q) (hr : Primrec R) :
    Primrec (fun z => polygonOK (b z) (p z) (q z) (R z)) :=
  polygonScan_pr hp hq hr (checkedFamily hb (regularGradient_pr hp hq (Primrec.succ.comp hr)))
    (C := fun z => pairOK (b z))
    (fun hs hf hg hv hhi => pairOK_pr (Finite.pull hb hs) hf hg hv hhi)

theorem segmentOK_pr (hb : Primrec₂ b) (hp : Primrec p) (hq : Primrec q) (hr : Primrec R) :
    Primrec (fun z => segmentOK (b z) (p z) (q z) (R z)) :=
  segmentScan_pr hp hq hr (checkedFamily hb (regularGradient_pr hp hq (Primrec.succ.comp hr)))
    (S := fun z => sideOK (b z))
    (fun hs hf hhi => sideOK_pr (Finite.pull hb hs) hf hhi)

theorem solve_primrec : Primrec solve := by
  have R := budgetRadius_pr.comp width_pr height_pr
  exact Primrec.or.comp
    (Primrec.or.comp pointTest_primrec (polygonOK_pr background_pr width_pr height_pr R))
    (segmentOK_pr background_pr width_pr height_pr R)

theorem solve_computable : Computable solve := solve_primrec.to_comp

#print axioms solve_primrec
#print axioms solve_computable

end Arena.Alt
