import Arena.FiniteMaskReject
import Arena.FiniteMaskEffective
import Arena.FiniteConeShotEffective

/-! Primitive recursion for the two branches of the exterior rejection
test and for the complete verification of every failed-supply history. -/

namespace Arena.Finite

variable {α : Type} [Primcodable α] {ns ms P : α → List Site}
  {p q D r : α → Nat} {c : α → Signed} {A B E : α → Region} {x : α → Site}

theorem forbidden_pr (ha : Primrec₂ A) (hb : Primrec₂ B) (he : Primrec₂ E) :
    Primrec₂ (fun z => forbidden (A z) (B z) (E z)) :=
  Primrec.or.comp ha (Primrec.not.comp (Primrec.or.comp hb he))

theorem relaxedTable_pr (hc : Primrec₂ c) (hm : Primrec ms) (hr : Primrec r) :
    Primrec₂ (fun z => relaxedTable (c z) (ms z) (r z)) :=
  Primrec.cond (Mask.exceptionsTest_pr hm hr) hc (Primrec.const (-1))

theorem relaxTest_pr (hn : Primrec ns) (hp : Primrec p) (hq : Primrec q)
    (hd : Primrec D) (hc : Primrec₂ c) (ha : Primrec₂ A) (hb : Primrec₂ B)
    (he : Primrec₂ E) (hm : Primrec ms) (hr : Primrec r) :
    Primrec (fun z => relaxTest (ns z) (p z) (q z) (D z) (c z) (A z) (B z) (E z) (ms z) (r z)) :=
  maskChangeTest_pr (Mask.basis_pr.comp hn hm) hp hq (Mask.depth_pr.comp hd hr)
    (relaxedTable_pr hc hm hr) (forbidden_pr ha hb he) hb hm hr

theorem supplyTable_pr (hc : Primrec₂ c) (hb : Primrec₂ B) (hx : Primrec x) :
    Primrec₂ (fun z => supplyTable (c z) (B z) (x z)) :=
  Primrec.ite ((Primrec.eq.comp Primrec.snd (hx.comp Primrec.fst)).or
    (Primrec.eq.comp hb (Primrec.const true)).not) hc (Primrec.const (-1))

theorem barred_pr (ha : Primrec₂ A) (hb : Primrec₂ B) (he : Primrec₂ E) (hP : Primrec P) :
    Primrec₂ (fun z => barred (A z) (B z) (E z) (P z)) :=
  Primrec.or.comp (forbidden_pr ha hb he) (mem_pr.comp Primrec.snd (hP.comp Primrec.fst)).decide

theorem target_pr (hx : Primrec x) : Primrec₂ (fun z => target (x z)) :=
  (Primrec.eq.comp Primrec.snd (hx.comp Primrec.fst)).decide

theorem supplyTest_pr (hn : Primrec ns) (hp : Primrec p) (hq : Primrec q)
    (hd : Primrec D) (hc : Primrec₂ c) (ha : Primrec₂ A) (hb : Primrec₂ B)
    (he : Primrec₂ E) (hm : Primrec ms) (hr : Primrec r) (hP : Primrec P) (hx : Primrec x) :
    Primrec (fun z => supplyTest (ns z) (p z) (q z) (D z) (c z)
      (A z) (B z) (E z) (ms z) (r z) (P z) (x z)) := by
  have depth := Primrec.succ.comp (Primrec.nat_add.comp hd
    (atlasSize_pr.comp (Primrec.list_cons.comp hx hP)))
  have width := Primrec.succ.comp (Primrec.nat_add.comp
    (Primrec.nat_add.comp hr (radius_pr.comp hx)) (atlasSize_pr.comp hm))
  exact maskRequestTest_pr (Mask.basis_pr.comp hn hm) hp hq depth
    (supplyTable_pr hc hb hx) (barred_pr ha hb he hP) (Primrec₂.const false)
    (target_pr hx) hm width

theorem runTest_pr (hn : Primrec ns) (hp : Primrec p) (hq : Primrec q)
    (hd : Primrec D) (hc : Primrec₂ c) (ha : Primrec₂ A) (hb : Primrec₂ B)
    (he : Primrec₂ E) (hm : Primrec ms) (hr : Primrec r) (hP : Primrec P) :
    Primrec (fun z => runTest (ns z) (p z) (q z) (D z)
      (c z) (A z) (B z) (E z) (ms z) (r z) (P z)) := by
  let step := fun (z : α) (a : Site × List Site × Bool) =>
    (a.1::a.2.1,a.2.2 && (B z a.1 && !(supplyTest (ns z) (p z) (q z) (D z)
       (c z) (A z) (B z) (E z) (ms z) (r z) a.2.1 a.1)))
  have hs : Primrec₂ step := by
    have root : Primrec (fun a : α × Site × List Site × Bool => a.1) := Primrec.fst
    have site : Primrec (fun a : α × Site × List Site × Bool => a.2.1) := Primrec.fst.comp Primrec.snd
    have tail : Primrec (fun a : α × Site × List Site × Bool => a.2.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
    have test := supplyTest_pr (hn.comp root) (hp.comp root) (hq.comp root) (hd.comp root)
      (pullSigned hc root) (pullRegion ha root) (pullRegion hb root) (pullRegion he root)
      (hm.comp root) (hr.comp root) tail site
    exact (Primrec.list_cons.comp site tail).pair
      (Primrec.and.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.and.comp (hb.comp root site) (Primrec.not.comp test)))
  exact Primrec.snd.comp (Primrec.list_foldr hP (Primrec.const ([],true)) hs)

theorem guardRead_pr (hc : Primrec₂ c) (hb : Primrec₂ B) :
    Primrec₂ (fun z => guardRead (c z) (B z)) :=
  Primrec.cond hb hc (Primrec.const (-1))

theorem escapeTest_pr {w : α → EscapeCode}
    (hn : Primrec ns) (hp : Primrec p) (hq : Primrec q)
    (hd : Primrec D) (hc : Primrec₂ c) (ha : Primrec₂ A) (hb : Primrec₂ B)
    (he : Primrec₂ E) (hm : Primrec ms) (hr : Primrec r) (hw : Primrec w) :
    Primrec (fun z => escapeTest (ns z) (p z) (q z) (D z)
      (c z) (A z) (B z) (E z) (ms z) (r z) (w z)) := by
  have hP := Primrec.fst.comp hw
  have a := Primrec.snd.comp hw
  have b := Primrec.snd.comp a
  have t := Primrec.snd.comp b
  have hX := Primrec.fst.comp a
  have hY := Primrec.fst.comp b
  have ht := Primrec.fst.comp t
  have init : Primrec₂ (fun z x => decide (x ∈ (w z).1)) :=
    (mem_pr.comp Primrec.snd (hP.comp Primrec.fst)).decide
  exact Primrec.and.comp (runTest_pr hn hp hq hd hc ha hb he hm hr hP)
    (shootTest_pr (Primrec.list_cons.comp hX (Primrec.list_cons.comp hY hn)) hp hq
      (Primrec.succ.comp (Primrec.nat_add.comp hd (abs_pr.comp ht)))
      (coneTable_pr (guardRead_pr hc hb) hX hY ht) init hX (Primrec.snd.comp t))

theorem rejectTest_pr {w : α → RejectCode}
    (hn : Primrec ns) (hp : Primrec p) (hq : Primrec q)
    (hd : Primrec D) (hc : Primrec₂ c) (ha : Primrec₂ A) (hb : Primrec₂ B)
    (he : Primrec₂ E) (hm : Primrec ms) (hr : Primrec r) (hw : Primrec w) :
    Primrec (fun z => rejectTest (ns z) (p z) (q z) (D z)
      (c z) (A z) (B z) (E z) (ms z) (r z) (w z)) :=
  Primrec.or.comp (escapeTest_pr hn hp hq hd hc ha hb he hm hr (Primrec.snd.comp hw))
    (Primrec.not.comp (relaxTest_pr hn hp hq hd hc ha hb he hm
      (Primrec.nat_add.comp hr (Primrec.fst.comp hw))))

#print axioms rejectTest_pr

end Arena.Finite
