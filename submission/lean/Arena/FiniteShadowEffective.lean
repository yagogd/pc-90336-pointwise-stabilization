import Arena.FiniteShadow
import Arena.FiniteFaceEffective
import Arena.AltBandEffective

/-! Primitive recursion for the marked shadow and for the complete
one-sided implication pair at a face. -/

namespace Arena.Finite

open Slope

variable {α : Type} [Primcodable α] {b : α → Field} {f : α → Alt.Face}
  {F G : α → Signed} {p q D : α → Nat} {k e : α → Int} {l : α → Template}

theorem pressure_pr (hf : FacePR f) : Primrec (fun z => pressure (f z)) :=
  Primrec.nat_add.comp (toll_pr.comp (Primrec.nat_add.comp hf.p hf.q) (Primrec.const 0))
    (speedLimit_pr hf)

theorem fitsTest_pr (hp : Primrec p) (hq : Primrec q) (hl : TemplatePR l)
    (hk : Primrec k) (hF : Primrec₂ F) :
    Primrec (fun z => fitsTest (p z) (q z) (l z) (k z) (F z)) := by
  unfold fitsTest
  apply Primrec.list_all (edges_pr.comp hp hq)
  exact (le_pr.comp (mul_pr.comp (hk.comp Primrec.fst) hl)
    (sub_pr.comp (hF.comp Primrec.fst (Primrec.snd.comp Primrec.snd))
      (hF.comp Primrec.fst (Primrec.fst.comp Primrec.snd)))).decide

theorem validBelow_pr (hb : Primrec₂ b) (hp : Primrec p) (hq : Primrec q)
    (hl : TemplatePR l) (hG : Primrec₂ G) (hF : Primrec₂ F) :
    Primrec (fun z => validBelow (b z) (p z) (q z) (l z) (G z) (F z)) := by
  unfold validBelow
  apply Primrec.list_all (residuesBox_pr.comp hp hq)
  unfold Primrec₂
  have v {dir : Site → Site} (hd : Primrec dir) :
      Primrec (fun z : α × Site => l z.1 z.2 (dir z.2)) :=
    hl.val Primrec.fst Primrec.snd (hd.comp Primrec.snd)
  have cond := lt_pr.comp hG hF
  have val := le_pr.comp (cast_pr.comp hb) (add_pr.comp (add_pr.comp (add_pr.comp
    (add_pr.comp (v east_pr) (v west_pr)) (v north_pr)) (v south_pr)) (Primrec.const 3))
  refine PrimrecPred.decide ((cond.not.or val).of_eq ?_)
  intro z
  exact or_iff_not_imp_left.trans (by simp)

theorem upTest_pr (hf : FacePR f) (hb : Primrec₂ b) (hF : Primrec₂ F) (hk : Primrec k) :
    Primrec (fun z => upTest (f z) (b z) (F z) (k z)) := by
  unfold upTest
  apply templateScan_pr hf.p hf.q (faceLimit_pr hf)
  intro γ _ g l hg hl
  exact Primrec.and.comp (lateralTest_pr (hf.pull hg) (pull hb hg) (Primrec.const 1) hl)
    (fitsTest_pr (hf.p.comp hg) (hf.q.comp hg) hl (hk.comp hg) (pullSigned hF hg))

theorem downTest_pr (hf : FacePR f) (hb : Primrec₂ b) (hG : Primrec₂ G)
    (hF : Primrec₂ F) (hk : Primrec k) :
    Primrec (fun z => downTest (f z) (b z) (G z) (F z) (k z)) := by
  unfold downTest
  apply templateScan_pr hf.p hf.q (faceLimit_pr hf)
  intro γ _ g l hg hl
  have fg := hf.pull hg
  exact Primrec.and.comp (Primrec.and.comp
    (validBelow_pr (pull hb hg) fg.p fg.q hl (pullSigned hG hg) (pullSigned hF hg))
    (fitsTest_pr fg.p fg.q hl (hk.comp hg) (pullSigned hF hg)))
    (memberTest_pr fg.p fg.q hl (moveRows_pr fg (Primrec.const (-1))))

theorem shadowBound_pr (hf : FacePR f) (hd : Primrec D) (hk : Primrec k) :
    Primrec (fun z => shadowBound (f z) (D z) (k z)) := by
  have n := pos_pr.comp hk
  exact Primrec.nat_add.comp n (Primrec.nat_mul.comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp n (pressure_pr hf))
      (Primrec.nat_mul.comp n (Primrec.succ.comp hd)))
    (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_add.comp hf.p hf.q)))

theorem namedScan_pr {B : α → Nat} {v : α → Site} {test : α → Signed → Bool}
    (hp : Primrec p) (hq : Primrec q) (hb : Primrec B) (hv : Primrec v)
    (ht : SignedTest test) :
    Primrec (fun z => namedScan (p z) (q z) (B z) (v z) (test z)) := by
  unfold namedScan
  apply signedAny_pr hp hq hb
  intro γ _ g u hg hu
  exact ht hg (phase_pr (hp.comp hg) (hq.comp hg) (hv.comp hg) hu)

theorem contactTest_pr (hp : Primrec p) (hq : Primrec q) (hG : Primrec₂ G) (hF : Primrec₂ F) :
    Primrec (fun z => contactTest (p z) (q z) (G z) (F z)) :=
  Primrec.and.comp (Primrec.list_all (residuesBox_pr.comp hp hq) (le_pr.comp₂ hG hF).decide)
    (Primrec.list_any (residuesBox_pr.comp hp hq) (Primrec.eq.comp₂ hG hF).decide)

theorem endpointTest_pr (hf : FacePR f) (hb : Primrec₂ b) (hd : Primrec D) (hk : Primrec k)
    (he : Primrec e) : Primrec (fun z => endpointTest (f z) (b z) (D z) (k z) (e z)) := by
  have v := times_pr.comp he hf.indexY
  have bd := shadowBound_pr hf hd hk
  unfold endpointTest
  apply Primrec.and.comp
  · exact ((Primrec.eq.comp hf.m (Primrec.const 0)).and
      ((lt_pr.comp (mul_pr.comp hk hf.lo) he).and
        (lt_pr.comp he (mul_pr.comp hk hf.hi)))).decide
  · apply namedScan_pr hf.p hf.q bd v
    intro γ _ g F hg hF
    apply Primrec.and.comp
    · exact upTest_pr (hf.pull hg) (pull hb hg) hF (hk.comp hg)
    · apply namedScan_pr (hf.p.comp hg) (hf.q.comp hg) (bd.comp hg) (v.comp hg)
      intro δ _ h G hh hG
      have root := hg.comp hh
      have fr := hf.pull root
      have hr := pullSigned hF hh
      exact Primrec.and.comp (Primrec.and.comp (contactTest_pr fr.p fr.q hG hr)
        (Alt.Face.testBand_pr (f := fun z => f (g (h z))) fr.p fr.q fr.t fr.s (pull hb root)
          (hd.comp root) (hk.comp root) (he.comp root) hG))
        (downTest_pr fr (pull hb root) hG hr (hk.comp root))

theorem violationTest_pr {den left right : α → Int} (hf : FacePR f) (hb : Primrec₂ b)
    (hD : Primrec D) (hd : Primrec den) (hl : Primrec left) (hr : Primrec right) :
    Primrec (fun z => violationTest (f z) (b z) (D z) (den z) (left z) (right z)) :=
  Primrec.or.comp (Primrec.or.comp (regularTest_pr hf hb hd hl hr)
    (endpointTest_pr hf hb hD hd hl)) (endpointTest_pr hf hb hD hd hr)

end Arena.Finite
