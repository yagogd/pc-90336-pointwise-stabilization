import Arena.PointInnerZone
import Arena.FinitePanels
import Arena.FiniteCoverEffective

/-! Primitive recursion for the whole inner verifier with arbitrary
finite lists of panels, rays, masks and witnesses. -/
namespace Arena.Pinned

open Arena.Finite

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 350000

variable {α : Type} [Primcodable α] {b a : α → Field} {p q k P Q D N A r B : α → Nat}
  {xs : α → Table} {ns V ms : α → List Site} {t : α → ShapeCode}
  {cs : α → List Alt.Trace.RayCode} {es : α → List PanelCode}
  {wall trace : α → List Table} {ws : α → List RejectCode}

theorem innerPairs_pr (he : Primrec es) (hu : Primrec wall) (hv : Primrec trace) :
    Primrec (fun z => innerPairs (es z) (wall z) (trace z)) := by
  unfold innerPairs
  apply Primrec.list_flatMap (catalog_pr.comp he (Primrec.list_cons.comp (Primrec.const []) hu))
  unfold Primrec₂
  apply Primrec.list_map (hv.comp Primrec.fst)
  exact (Primrec.snd.comp Primrec.fst).pair Primrec.snd

theorem innerTest_pr (hb : Primrec₂ b) (hp : Primrec p) (hq : Primrec q)
    (hx : Primrec xs) (ha : Primrec₂ a) (hv : Primrec V) (hk : Primrec k)
    (ht : Primrec t) (hN : Primrec N) (hc : Primrec cs) (hA : Primrec A)
    (hn : Primrec ns) (hP : Primrec P) (hQ : Primrec Q) (hD : Primrec D) (he : Primrec es)
    (hm : Primrec ms) (hr : Primrec r) (hB : Primrec B) (hw : Primrec ws)
    (pp : ∀ z, 0 < p z) (pq : ∀ z, 0 < q z)
    (pP : ∀ z, 0 < P z) (pQ : ∀ z, 0 < Q z) :
    Primrec (fun z => innerTest (b z) (p z) (q z) (xs z) (a z) (V z) (k z) (t z)
      (N z) (cs z) (A z) (ns z) (P z) (Q z) (D z) (es z) (ms z) (r z) (B z) (ws z)) := by
  let W z := wallPeriod (P z) (Q z) ((es z).map (readPanel (p z) (q z)))
  have htW : Primrec W := Alt.Trace.period_pr hP hQ (panelPairs_pr hp hq he)
  have pos (z) : 0 < W z := wallPeriod_pos (pP z) (pQ z) _
  have pairs := innerPairs_pr he (wallTables_pr hn htW hD)
    (Alt.Trace.maskTables_pr hn hP hQ hD hA (Alt.Trace.rays_pr hp hq hc))
  have g : Primrec (fun z : (α × (SelectionCode × Table)) × RejectCode => z.1.1) :=
    Primrec.fst.comp Primrec.fst
  have run := innerCase_pr (pull hb g) (hp.comp g) (hq.comp g) (hx.comp g) (pull ha g) (hv.comp g)
      (hk.comp g) (ht.comp g) (hN.comp g) (hc.comp g) (hA.comp g) (hn.comp g) (hP.comp g)
      (hQ.comp g) (hD.comp g) (htW.comp g) (hm.comp g) (hr.comp g) (hB.comp g)
      (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd
      (fun z => pp z.1.1) (fun z => pq z.1.1) (fun z => pP z.1.1)
      (fun z => pQ z.1.1) (fun z => pos z.1.1)
  have all := coverTest_pr (test:=fun (z : α) (l : SelectionCode × Table) =>
    innerCase (b z) (p z) (q z) (xs z) (a z) (V z) (k z) (t z) (N z) (cs z)
      (A z) (ns z) (P z) (Q z) (D z) (W z) (ms z) (r z) (B z) l.1 l.2) pairs run hw
  exact all

#print axioms innerTest_pr
end Arena.Pinned
