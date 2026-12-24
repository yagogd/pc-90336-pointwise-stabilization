import Arena.FinitePinsTest
import Arena.FiniteStripEffective
import Arena.FiniteVertexEffective
import Arena.FiniteShapeEffective

/-! Primitive-recursive pin checks and sector-tail checks. -/

namespace Arena.Finite

open Slope

variable {α : Type} [Primcodable α] {b a : α → Field} {xs : α → Table} {h c : α → Signed}
  {p q P Q D r : α → Nat} {ns V : α → List Site} {X Y : α → Site}

theorem clampTest_pr (hx : Primrec xs) (ha : Primrec₂ a) (hh : Primrec₂ h) :
    Primrec (fun z => clampTest (xs z) (a z) (h z)) :=
  Primrec.list_all (sources_pr.comp hx) (le_pr.comp hh (cast_pr.comp ha)).decide

theorem starTest_pr (hb : Primrec₂ b) (hx : Primrec xs) (ha : Primrec₂ a) (hh : Primrec₂ h) :
    Primrec (fun z => starTest (b z) (xs z) (a z) (h z)) :=
  Primrec.list_all (sources_pr.comp hx) ((Primrec.eq.comp hh (cast_pr.comp ha)).and
    (le_pr.comp (res_pr (deposit_pr hb hx) hh) (Primrec.const 3))).decide

theorem saturatedRead_pr (hx : Primrec xs) (ha : Primrec₂ a) (hh : Primrec₂ h) :
    Primrec₂ (fun z => saturatedRead (xs z) (a z) (h z)) :=
  ((mem_pr.comp Primrec.snd ((sources_pr.comp hx).comp Primrec.fst)).and
    (Primrec.eq.comp hh (cast_pr.comp ha))).decide

theorem saturationInside_pr (hx : Primrec xs) (ha : Primrec₂ a) (hh : Primrec₂ h)
    (hY : Primrec Y) (hr : Primrec r) :
    Primrec (fun z => saturationInside (xs z) (a z) (h z) (Y z) (r z)) :=
  Primrec.list_all (sources_pr.comp hx) (implies_pr (Primrec.eq.comp hh (cast_pr.comp ha))
    (Primrec.nat_le.comp (abs_pr.comp (projection_pr.comp (hY.comp Primrec.fst) Primrec.snd))
      (hr.comp Primrec.fst))).decide

theorem stableTest_pr (hb : Primrec₂ b) (hp : Primrec p) (hq : Primrec q) :
    Primrec (fun z => stableTest (b z) (p z) (q z)) :=
  Primrec.list_all (residuesBox_pr.comp hp hq) (Primrec.nat_le.comp hb (Primrec.const 3)).decide

theorem tailEqTest_pr (hn : Primrec ns) (hP : Primrec P) (hQ : Primrec Q)
    (hd : Primrec D) (hc : Primrec₂ c) (hY : Primrec Y) (hr : Primrec r)
    (hp : Primrec p) (hq : Primrec q) (hb : Primrec₂ b) :
    Primrec (fun z => tailEqTest (ns z) (P z) (Q z) (D z) (c z)
      (Y z) (r z) (p z) (q z) (b z)) := by
  unfold tailEqTest
  apply atlasAll_pr (Primrec.list_cons.comp hY hn) (Primrec.nat_mul.comp hP hp)
    (Primrec.nat_mul.comp hQ hq) (Primrec.succ.comp (Primrec.nat_add.comp hd hr))
  exact (implies_pr (le_pr.comp (cast_pr.comp (hr.comp Primrec.fst))
    (projection_pr.comp (hY.comp Primrec.fst) Primrec.snd))
    (Primrec.eq.comp hc (cast_pr.comp hb))).decide

theorem endGeometry_pr (hb : Primrec₂ b) (hV : Primrec V) (hX : Primrec X) (hY : Primrec Y)
    (hp : Primrec p) (hq : Primrec q) (hi : Primrec r) :
    Primrec (fun z => endGeometry (b z) (V z) (X z) (Y z) (p z) (q z) (r z)) := by
  have pos := ((Primrec.nat_lt.comp (Primrec.const 0) hi).and
    (mem_pr.comp (times_pr.comp (cast_pr.comp hi) hY) hV)).decide
  have f := Primrec.not.comp (offerTest_pr hb hp hq hX hY (Primrec.const false))
  have g := Primrec.not.comp (offerTest_pr hb hp hq (negSite_pr.comp hX) hY (Primrec.const false))
  exact Primrec.or.comp (sidePolarTest_pr hb hp hq hY) (Primrec.and.comp pos (Primrec.and.comp f g))

theorem endTest_pr {w : α → EndCode} (hn : Primrec ns) (hP : Primrec P) (hQ : Primrec Q)
    (hd : Primrec D) (hc : Primrec₂ c) (hV : Primrec V) (hX : Primrec X) (hY : Primrec Y)
    (hp : Primrec p) (hq : Primrec q) (hr : Primrec r) (hw : Primrec w) :
    Primrec (fun z => endTest (ns z) (P z) (Q z) (D z) (c z)
      (V z) (X z) (Y z) (p z) (q z) (r z) (w z)) := by
  have hb := atlasRead_pr (Primrec.const []) hp hq (Primrec.const 0) (Primrec.fst.comp hw)
  exact Primrec.and.comp (Primrec.and.comp (stableTest_pr hb hp hq)
    (tailEqTest_pr hn hP hQ hd hc hY hr hp hq hb))
      (endGeometry_pr hb hV hX hY hp hq (Primrec.snd.comp hw))

end Arena.Finite
