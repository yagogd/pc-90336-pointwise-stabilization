import Arena.AltBandBounds

/-! Primitive recursion for the bounded cylinder test. -/
namespace Arena.Alt.Face
open Arena.Slope Arena.Finite

variable {α : Type} [Primcodable α] {f : α → Face} {b : α → Field}
  {g h G : α → Signed} {D : α → Nat} {k e i j c : α → Int}

namespace GeometryPR
variable (a : GeometryPR f)
include a

theorem amount_pr (hh : Primrec₂ h) (hi : Primrec i) (hj : Primrec j) :
    Primrec (fun z => (f z).amount (h z) (i z) (j z)) :=
  sub_pr.comp (hh.comp Primrec.id (a.tr_pr (Primrec.const O) hj))
    (hh.comp Primrec.id (a.tr_pr (Primrec.const O) hi))

theorem localCheck_pr (hb : Primrec₂ b) (hk : Primrec k) (hg : Primrec₂ g)
    (hh : Primrec₂ h) (hi : Primrec i) (hj : Primrec j) (hc : Primrec c) :
    Primrec₂ (fun z => (f z).localCheck (b z) (k z) (g z) (h z) (i z) (j z) (c z)) := by
  have a' : GeometryPR (fun z : α × Site => f z.1) := a.pull Primrec.fst
  have hy := a'.Y_pr Primrec.snd
  have big := Primrec.nat_lt.comp (a'.collar_pr (hk.comp Primrec.fst)) (abs_pr.comp hy)
  have wide := Primrec.nat_lt.comp a'.width_pr (abs_pr.comp hy)
  have u := hh.comp Primrec.fst (a'.tr_pr Primrec.snd (hi.comp Primrec.fst))
  have v := hh.comp Primrec.fst (a'.tr_pr Primrec.snd (hj.comp Primrec.fst))
  exact Primrec.and.comp
    (Primrec.and.comp
      (Primrec.or.comp big.decide (Primrec.eq.comp hh hg).decide)
      (Primrec.or.comp
        (Primrec.or.comp (lt_pr.comp hy (Primrec.const 0)).decide
          (le_pr.comp (hj.comp Primrec.fst) hy).decide)
        (le_pr.comp (res_pr hb hh) (Primrec.const 3)).decide))
    (Primrec.or.comp wide.decide
      (Primrec.eq.comp v (add_pr.comp u (hc.comp Primrec.fst))).decide)

theorem trialCheck_pr (hb : Primrec₂ b) (hD : Primrec D) (hk : Primrec k)
    (hg : Primrec₂ g) (hh : Primrec₂ h) (hi : Primrec i) (hj : Primrec j) :
    Primrec (fun z => (f z).trialCheck (b z) (D z) (k z) (g z) (h z) (i z) (j z)) := by
  have hc := a.amount_pr hh hi hj
  exact Primrec.and.comp
    (Primrec.and.comp
      (Primrec.and.comp (le_pr.comp (cast_pr.comp (a.collar_pr hk)) hi).decide
        (lt_pr.comp hi hj).decide)
      (le_pr.comp hc (Primrec.const 0)).decide)
    (Primrec.list_all (fortSquare_pr.comp (a.searchRadius_pr hD hk))
      (a.localCheck_pr hb hk hg hh hi hj hc))

theorem tableCheck_pr (hb : Primrec₂ b) (hD : Primrec D) (hk : Primrec k)
    (hg : Primrec₂ g) (hh : Primrec₂ h) :
    Primrec (fun z => (f z).tableCheck (b z) (D z) (k z) (g z) (h z)) := by
  have list := Primrec.list_range.comp (Primrec.succ.comp (a.limit_pr hD hk))
  have hfst : Primrec (fun z : (α × Nat) × Nat => z.1.1) := Primrec.fst.comp Primrec.fst
  unfold tableCheck
  apply Primrec.list_any list
  unfold Primrec₂
  apply Primrec.list_any (list.comp Primrec.fst)
  exact (a.pull hfst).trialCheck_pr (Finite.pull hb hfst) (hD.comp hfst) (hk.comp hfst)
    (pullSigned hg hfst) (pullSigned hh hfst) (cast_pr.comp (Primrec.snd.comp Primrec.fst))
    (cast_pr.comp Primrec.snd)

theorem risingTest_pr (hb : Primrec₂ b) (hD : Primrec D) (hk : Primrec k)
    (hg : Primrec₂ g) :
    Primrec (fun z => (f z).risingTest (b z) (D z) (k z) (g z)) := by
  have hr := a.searchRadius_pr hD hk
  unfold risingTest
  apply anyLabel_pr (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_mul.comp hD hr))
    (fortSquare_pr.comp hr)
  have a' : GeometryPR (fun z : α × Table => f z.1) := a.pull Primrec.fst
  have read : Primrec₂ (fun z : α × Table => lookup z.2) := Finite.pull lookup_pr Primrec.snd
  exact a'.tableCheck_pr (weaken hb) (hD.comp Primrec.fst) (hk.comp Primrec.fst)
    (weakenSigned hg) (a'.readTable_pr (hD.comp Primrec.fst) (hk.comp Primrec.fst)
      (weakenSigned hg) read)

end GeometryPR

theorem testBand_pr (hp : Primrec (fun z => (f z).p)) (hq : Primrec (fun z => (f z).q))
    (ht : Primrec (fun z => (f z).t)) (hs : Primrec (fun z => (f z).s))
    (hb : Primrec₂ b) (hD : Primrec D) (hk : Primrec k) (he : Primrec e) (hG : Primrec₂ G) :
    Primrec (fun z => (f z).testBand (b z) (D z) (k z) (e z) (G z)) := by
  have a : GeometryPR f := ⟨hp,hq,ht,hs⟩
  have hg : Primrec₂ (fun z x => ceil (k z).natAbs (G z x)) :=
    neg_pr.comp (quotient_pr.comp (neg_pr.comp hG) ((abs_pr.comp hk).comp Primrec.fst))
  exact Primrec.ite (lt_pr.comp he (Primrec.const 0)) (a.flip.risingTest_pr hb hD hk hg)
    (a.risingTest_pr hb hD hk hg)

#print axioms testBand_pr

end Arena.Alt.Face
