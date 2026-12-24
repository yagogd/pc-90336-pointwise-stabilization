import Arena.AltTraceFlat
import Arena.FiniteOfferEffective
import Arena.FinitePhaseEffective

/-! Primitive recursion for the recurrent-normalization certificate. -/
namespace Arena.Alt.Trace
open Arena.Point Arena.Slope Arena.Finite

variable {α : Type} [Primcodable α] {p q : α → Nat} {b : α → Field}
    {a G : α → Signed} {x Y i : α → Site}

theorem loss_pr (hg : Primrec₂ G) (hx : Primrec x) :
    Primrec₂ (fun z => loss (G z) (x z)) :=
  Primrec.ite (le_pr.comp ((hg.comp Primrec.id hx).comp Primrec.fst) hg)
    (Primrec.const 0) (Primrec.const 1)

theorem climbs_pr (ha : Primrec₂ a) (hp : Primrec p) (hq : Primrec q) (hg : Primrec₂ G) :
    Primrec (fun z => climbs (a z) (p z) (q z) (G z)) := by
  unfold climbs
  apply Primrec.list_all (residuesBox_pr.comp hp hq)
  have inc : Primrec (fun z : α × Site => incoming (loss (G z.1) z.2) z.2) :=
    incoming_pr (loss_pr (weakenSigned hg) Primrec.snd) Primrec.snd
  exact (le_pr.comp (add_pr.comp ha (cast_pr.comp inc)) (Primrec.const 3)).decide

theorem labelScan_pr (ha : Primrec₂ a) (hp : Primrec p) (hq : Primrec q) (hy : Primrec Y) :
    Primrec (fun z => labelScan (a z) (p z) (q z) (Y z)) := by
  have s := residuesBox_pr.comp hp hq
  unfold labelScan
  apply anyLabel_pr (budget_pr.comp s (radius_pr.comp hy)) s
  apply climbs_pr (weakenSigned ha) (hp.comp Primrec.fst) (hq.comp Primrec.fst)
  have labels : Primrec₂ (fun z : α × Table => periodicLabels (p z.1) (q z.1) (lookup z.2)) :=
    periodicLabels_pr (hp.comp Primrec.fst) (hq.comp Primrec.fst) (pull lookup_pr Primrec.snd)
  exact sub_pr.comp (cast_pr.comp labels)
    (projection_pr.comp (hy.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)

theorem flatTest_pr (hb : Primrec₂ b) (hp : Primrec p) (hq : Primrec q) (hi : Primrec i) :
    Primrec (fun z => flatTest (b z) (p z) (q z) (i z)) := by
  have t : Primrec (fun z => lattice (p z) (q z) (i z)) :=
    (mul_pr.comp (Primrec.fst.comp hi) (cast_pr.comp hp)).pair
      (mul_pr.comp (Primrec.snd.comp hi) (cast_pr.comp hq))
  unfold flatTest
  apply Primrec.not.comp
  refine phaseScan_pr (test := fun z f =>
    labelScan (res (b z) f) (p z) (q z) (neg (lattice (p z) (q z) (i z))))
      hb hp hq (Primrec.const O) ?_
  intro γ _ s f hs hf
  exact labelScan_pr (res_pr (pull hb hs) hf) (hp.comp hs) (hq.comp hs)
    ((negSite_pr.comp t).comp hs)

#print axioms flatTest_pr
end Arena.Alt.Trace
