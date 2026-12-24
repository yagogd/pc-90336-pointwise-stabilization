import Arena.FiniteVertex
import Arena.FiniteOfferEffective
import Arena.FinitePassEffective

/-! Primitive recursion for polarity, directions and the four local phase
tests at vertices. No witness is selected by a noncomputable operation. -/

namespace Arena.Finite

variable {α : Type} [Primcodable α] {b : α → Field} {p q : α → Nat}
  {n X Y v : α → Site} {dx dy : α → Bool}

theorem fullInspect_pr {a : α → Field} (hb : Primrec₂ b) (hp : Primrec p)
    (hq : Primrec q) (hn : Primrec n) (ha : Primrec₂ a) :
    Primrec (fun z => fullInspect (b z) (p z) (q z) (n z) (a z)) := by
  have bad : Primrec₂ (fun z : α × Site => badEdge (n z.1) 1 0
      (periodicLabels (p z.1) (q z.1) (a z.1)) z.2) :=
    badEdge_pr (hn.comp Primrec.fst) (Primrec.const 1) (Primrec.const 0)
      (weaken (periodicLabels_pr hp hq ha)) Primrec.snd
  unfold fullInspect
  apply Primrec.list_all (residuesBox_pr.comp hp hq)
  exact (Primrec.nat_le.comp
    (Primrec.nat_add.comp hb (incoming_pr bad Primrec.snd)) (Primrec.const 3)).decide

theorem fullFrontTest_pr (hb : Primrec₂ b) (hp : Primrec p) (hq : Primrec q)
    (hn : Primrec n) : Primrec (fun z => fullFrontTest (b z) (p z) (q z) (n z)) := by
  have box := residuesBox_pr.comp hp hq
  unfold fullFrontTest
  apply Primrec.or.comp (Primrec.eq.comp hn (Primrec.const O)).decide
  apply anyLabel_pr (budget_pr.comp box (radius_pr.comp hn)) box
  unfold Primrec₂
  exact fullInspect_pr (weaken hb) (hp.comp Primrec.fst) (hq.comp Primrec.fst)
    (hn.comp Primrec.fst) (pull lookup_pr Primrec.snd)

theorem fullNormals_pr (hb : Primrec₂ b) (hp : Primrec p) (hq : Primrec q) :
    Primrec (fun z => fullNormals (b z) (p z) (q z)) := by
  unfold fullNormals
  apply list_filter_pr (fortSquare_pr.comp (labelScale_pr.comp hp hq))
  unfold Primrec₂
  exact fullFrontTest_pr (weaken hb) (hp.comp Primrec.fst) (hq.comp Primrec.fst) Primrec.snd

theorem halfNormals_pr (hb : Primrec₂ b) (hp : Primrec p) (hq : Primrec q) :
    Primrec (fun z => halfNormals (b z) (p z) (q z)) := by
  unfold halfNormals
  apply list_filter_pr (fortSquare_pr.comp (labelScale_pr.comp hp hq))
  unfold Primrec₂
  exact hasHalfFort_pr (weaken hb) (hp.comp Primrec.fst) (hq.comp Primrec.fst) Primrec.snd

theorem positiveRow_pr : Primrec positiveRow :=
  Linear.lt_pr.comp (Primrec.const (Linear.const 0)) dotForm_pr

theorem weakRow_pr : Primrec weakRow :=
  Linear.le_pr.comp (Primrec.const (Linear.const 0)) dotForm_pr

theorem forcedRow_pr : Primrec₂ forcedRow :=
  Primrec.cond Primrec.snd (weakRow_pr.comp Primrec.fst) (positiveRow_pr.comp Primrec.fst)

theorem polarRows_pr : Primrec polarRows := by
  unfold polarRows
  apply Primrec.list_map Primrec.id
  exact Linear.le_pr.comp (dotForm_pr.comp Primrec.snd) (Primrec.const (Linear.const 0))

theorem hasPositive_pr : Primrec₂ hasPositive :=
  Linear.solve_pr.comp (Primrec.list_cons.comp (positiveRow_pr.comp Primrec.snd) Primrec.fst)

theorem excludes_pr : Primrec₂ excludes := by
  unfold Primrec₂ excludes
  apply Primrec.list_all Primrec.snd
  exact Primrec.not.comp (hasPositive_pr.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)

theorem directionTest_pr (hb : Primrec₂ b) (hp : Primrec p) (hq : Primrec q)
    (hX : Primrec X) (hY : Primrec Y) (hdx : Primrec dx) (hdy : Primrec dy) :
    Primrec (fun z => directionTest (b z) (p z) (q z) (X z) (Y z) (dx z) (dy z)) := by
  have rows := Primrec.list_cons.comp (forcedRow_pr.comp hX hdy)
    (Primrec.list_cons.comp (forcedRow_pr.comp hY hdx)
      (polarRows_pr.comp (fullNormals_pr hb hp hq)))
  unfold directionTest
  apply Primrec.list_any (Primrec.const axes)
  exact hasPositive_pr.comp (rows.comp Primrec.fst) Primrec.snd

theorem sideDirTest_pr (hb : Primrec₂ b) (hp : Primrec p) (hq : Primrec q)
    (hY : Primrec Y) :
    Primrec (fun z => sideDirTest (b z) (p z) (q z) (Y z)) :=
  hasPositive_pr.comp (polarRows_pr.comp (fullNormals_pr hb hp hq)) hY

theorem conePolarTest_pr (hb : Primrec₂ b) (hp : Primrec p) (hq : Primrec q)
    (hX : Primrec X) (hY : Primrec Y) :
    Primrec (fun z => conePolarTest (b z) (p z) (q z) (X z) (Y z)) :=
  excludes_pr.comp (Primrec.list_cons.comp (weakRow_pr.comp hX)
    (Primrec.list_cons.comp (weakRow_pr.comp hY) (Primrec.const []))) (halfNormals_pr hb hp hq)

theorem sidePolarTest_pr (hb : Primrec₂ b) (hp : Primrec p) (hq : Primrec q)
    (hY : Primrec Y) :
    Primrec (fun z => sidePolarTest (b z) (p z) (q z) (Y z)) :=
  excludes_pr.comp (Primrec.list_cons.comp (weakRow_pr.comp hY) (Primrec.const []))
    (halfNormals_pr hb hp hq)

theorem pairVertexTest_pr (hb : Primrec₂ b) (hp : Primrec p) (hq : Primrec q)
    (hv : Primrec v) (hX : Primrec X) (hY : Primrec Y)
    (hdx : Primrec dx) (hdy : Primrec dy) :
    Primrec (fun z => pairVertexTest (b z) (p z) (q z) (v z) (X z) (Y z) (dx z) (dy z)) := by
  unfold pairVertexTest
  apply representativeScan_pr hb hp hq hv
  intro γ _ f c hf hc
  exact Primrec.and.comp (directionTest_pr hc (hp.comp hf) (hq.comp hf) (hX.comp hf)
    (hY.comp hf) (hdx.comp hf) (hdy.comp hf))
    (Primrec.and.comp
      (Primrec.not.comp (offerTest_pr hc (hp.comp hf) (hq.comp hf)
        (hX.comp hf) (hY.comp hf) (hdx.comp hf)))
      (Primrec.not.comp (offerTest_pr hc (hp.comp hf) (hq.comp hf)
        (hY.comp hf) (hX.comp hf) (hdy.comp hf))))

theorem sideVertexTest_pr (hb : Primrec₂ b) (hp : Primrec p) (hq : Primrec q)
    (hv : Primrec v) (hX : Primrec X) (hY : Primrec Y) :
    Primrec (fun z => sideVertexTest (b z) (p z) (q z) (v z) (X z) (Y z)) := by
  unfold sideVertexTest
  apply representativeScan_pr hb hp hq hv
  intro γ _ f c hf hc
  exact Primrec.and.comp (sideDirTest_pr hc (hp.comp hf) (hq.comp hf) (hY.comp hf))
    (Primrec.and.comp
      (Primrec.not.comp (offerTest_pr hc (hp.comp hf) (hq.comp hf)
        (hX.comp hf) (hY.comp hf) (Primrec.const false)))
      (Primrec.not.comp (offerTest_pr hc (hp.comp hf) (hq.comp hf)
        (negSite_pr.comp (hX.comp hf)) (hY.comp hf) (Primrec.const false))))

theorem coneZeroTest_pr (hb : Primrec₂ b) (hp : Primrec p) (hq : Primrec q)
    (hX : Primrec X) (hY : Primrec Y) :
    Primrec (fun z => coneZeroTest (b z) (p z) (q z) (X z) (Y z)) := by
  unfold coneZeroTest
  apply representativeScan_pr hb hp hq (Primrec.const O)
  intro γ _ f c hf hc
  exact conePolarTest_pr hc (hp.comp hf) (hq.comp hf) (hX.comp hf) (hY.comp hf)

theorem sideZeroTest_pr (hb : Primrec₂ b) (hp : Primrec p) (hq : Primrec q)
    (hY : Primrec Y) :
    Primrec (fun z => sideZeroTest (b z) (p z) (q z) (Y z)) := by
  unfold sideZeroTest
  apply representativeScan_pr hb hp hq (Primrec.const O)
  intro γ _ f c hf hc
  exact sidePolarTest_pr hc (hp.comp hf) (hq.comp hf) (hY.comp hf)

end Arena.Finite
