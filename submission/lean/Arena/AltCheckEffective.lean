import Arena.AltCheck
import Arena.FiniteShadowEffective
import Arena.FiniteRatesEffective
import Arena.FiniteOfferEffective

/-! Primitive-recursive implementation of both finite tests. -/
namespace Arena.Alt.Face
open Arena.Finite

variable {α : Type} [Primcodable α] {f : α → Face} {b : α → Field}
  {D : α → Nat} {hi : α → Bool}

theorem rawDen_pr : Primrec₂ rawDen :=
  mul_pr.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)

theorem rawRight_pr : Primrec₂ rawRight :=
  mul_pr.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)

theorem rawLeft_pr : Primrec₂ rawLeft :=
  mul_pr.comp (neg_pr.comp (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.fst)

theorem pairScan_pr {test : α → Fraction → Fraction → Bool}
    (hf : FacePR f) (hb : Primrec₂ b)
    (ht : Primrec (fun z : (α × Fraction) × Fraction => test z.1.1 z.1.2 z.2)) :
    Primrec (fun a => (f a).pairScan (b a) (test a)) := by
  have up := rateList_pr hf.p hf.q hf.t (pos_pr.comp hf.hi)
  have dn := rateList_pr hf.p hf.q (negSite_pr.comp hf.t) (negPart_pr.comp hf.lo)
  have back : Primrec (fun z : (α × Fraction) × Fraction => z.1.1) :=
    Primrec.fst.comp Primrec.fst
  unfold pairScan
  apply Primrec.list_any up
  unfold Primrec₂
  apply Primrec.and.comp
  · exact Primrec.not.comp (passTest_pr (weaken hb) (hf.p.comp Primrec.fst)
      (hf.q.comp Primrec.fst) (hf.t.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd))
  apply Primrec.list_any (dn.comp Primrec.fst)
  exact Primrec.and.comp
    (Primrec.not.comp (passTest_pr (Finite.pull hb back) (hf.p.comp back) (hf.q.comp back)
      (negSite_pr.comp (hf.t.comp back)) (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd))) ht

theorem faceTest_pr (hf : FacePR f) (hb : Primrec₂ b) (hD : Primrec D) :
    Primrec (fun a => (f a).faceTest (b a) (D a)) := by
  have back : Primrec (fun z : (α × Fraction) × Fraction => z.1.1) :=
    Primrec.fst.comp Primrec.fst
  have h := hf.pull back
  unfold faceTest
  apply Primrec.ite (Primrec.eq.comp hf.m (Primrec.const 0))
  · apply pairScan_pr hf hb
    exact Primrec.not.comp
      (violationTest_pr h (Finite.pull hb back) (hD.comp back)
        (rawDen_pr.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
        (rawLeft_pr.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
        (rawRight_pr.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))
  exact Primrec.not.comp
    (violationTest_pr hf hb hD (Primrec.const 1) (Primrec.const 0) (Primrec.const 0))

theorem doubleTest_pr (hf : FacePR f) (hb : Primrec₂ b) (hhi : Primrec hi) :
    Primrec (fun a => (f a).doubleTest (b a) (hi a)) := by
  have back : Primrec (fun z : (α × Fraction) × Fraction => z.1.1) :=
    Primrec.fst.comp Primrec.fst
  have hr : Primrec (fun z : (α × Fraction) × Fraction => z.1.2) := Primrec.snd.comp Primrec.fst
  have den := rawDen_pr.comp hr Primrec.snd
  unfold doubleTest
  apply Primrec.ite (Primrec.eq.comp hf.m (Primrec.const 0))
  · apply pairScan_pr hf hb
    exact Primrec.ite (Primrec.eq.comp (hhi.comp back) (Primrec.const true))
      (lt_pr.comp (rawRight_pr.comp hr Primrec.snd) (mul_pr.comp den (hf.hi.comp back))).decide
      (lt_pr.comp (mul_pr.comp den (hf.lo.comp back)) (rawLeft_pr.comp hr Primrec.snd)).decide
  exact Primrec.const true

#print axioms faceTest_pr
#print axioms doubleTest_pr

end Arena.Alt.Face
