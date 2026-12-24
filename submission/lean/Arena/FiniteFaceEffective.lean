import Arena.FiniteFace
import Arena.FinitePassEffective

/-! Primitive-recursive family of tests for face data. No coding of proof
fields in a face or a rate certificate is needed. -/

namespace Arena.Finite

open Slope

variable {α β : Type} [Primcodable α] [Primcodable β]

structure FacePR (f : α → Alt.Face) : Prop where
  p : Primrec (fun z => (f z).p)
  q : Primrec (fun z => (f z).q)
  t : Primrec (fun z => (f z).t)
  s : Primrec (fun z => (f z).s)
  m : Primrec (fun z => (f z).m)
  lo : Primrec (fun z => (f z).lo)
  hi : Primrec (fun z => (f z).hi)

variable {f : α → Alt.Face} {b : α → Field} {l m : α → Template}

theorem FacePR.pull (hf : FacePR f) {g : β → α} (hg : Primrec g) :
    FacePR (fun z => f (g z)) :=
  ⟨hf.p.comp hg,hf.q.comp hg,hf.t.comp hg,hf.s.comp hg,
    hf.m.comp hg,hf.lo.comp hg,hf.hi.comp hg⟩

theorem FacePR.indexZ (hf : FacePR f) : Primrec (fun z => (f z).indexZ) :=
  (Primrec.snd.comp hf.s).pair (neg_pr.comp (Primrec.fst.comp hf.s))

theorem FacePR.indexY (hf : FacePR f) : Primrec (fun z => (f z).indexY) :=
  normal_pr.comp hf.t

theorem speedLimit_pr (hf : FacePR f) : Primrec (fun z => speedLimit (f z)) :=
  Primrec.nat_add.comp
    (Primrec.nat_mul.comp (abs_pr.comp hf.m) (radius_pr.comp hf.indexZ))
    (Primrec.nat_mul.comp (Primrec.nat_add.comp (abs_pr.comp hf.lo) (abs_pr.comp hf.hi))
      (radius_pr.comp hf.indexY))

theorem faceLimit_pr (hf : FacePR f) : Primrec (fun z => faceLimit (f z)) :=
  limit_pr hf.p hf.q (speedLimit_pr hf)

theorem faceRows_pr (hf : FacePR f) : Primrec (fun z => faceRows (f z)) :=
  Primrec.list_append.comp
    (Linear.eq_pr.comp (dotForm_pr.comp hf.t) (Linear.const_pr.comp hf.m))
    (Primrec.list_cons.comp (Linear.lt_pr.comp (Linear.const_pr.comp hf.lo) (dotForm_pr.comp hf.s))
      (Primrec.list_cons.comp (Linear.lt_pr.comp (dotForm_pr.comp hf.s) (Linear.const_pr.comp hf.hi))
        (Primrec.const [])))

theorem moveRows_pr {σ : α → Int} (hf : FacePR f) (hs : Primrec σ) :
    Primrec (fun z => moveRows (f z) (σ z)) :=
  Primrec.list_cons.comp
    (Linear.lt_pr.comp (Primrec.const (Linear.const 0)) (Linear.scale_pr.comp hs
      (Linear.sub_pr.comp (dotForm_pr.comp hf.t) (Linear.const_pr.comp hf.m))))
    (Primrec.const [])

theorem zeroRows_pr : Primrec zeroRows :=
  Linear.eq_pr.comp dotForm_pr (Primrec.const (Linear.const 0))

theorem gapRows_pr {s : α → Site} {den left right : α → Int} (hs : Primrec s)
    (hd : Primrec den) (hl : Primrec left) (hr : Primrec right) :
    Primrec (fun z => gapRows (s z) (den z) (left z) (right z)) := by
  have v := Linear.scale_pr.comp hd (dotForm_pr.comp hs)
  exact Primrec.list_cons.comp (Linear.lt_pr.comp (Linear.const_pr.comp hl) v)
    (Primrec.list_cons.comp (Linear.lt_pr.comp v (Linear.const_pr.comp hr)) (Primrec.const []))

theorem lateralTest_pr {σ : α → Int} (hf : FacePR f) (hb : Primrec₂ b) (hs : Primrec σ)
    (hl : TemplatePR l) : Primrec (fun z => lateralTest (f z) (b z) (σ z) (l z)) :=
  Primrec.and.comp (validTest_pr hb hf.p hf.q hl)
    (memberTest_pr hf.p hf.q hl (moveRows_pr hf hs))

theorem jointTest_pr {s : α → Linear.System} (hf : FacePR f) (hl : TemplatePR l)
    (hm : TemplatePR m) (hs : Primrec s) :
    Primrec (fun z => jointTest (f z) (l z) (m z) (s z)) :=
  memberTest_pr hf.p hf.q (joint_pr (Primrec.const 1) hl hm)
    (Primrec.list_append.comp (faceRows_pr hf) hs)

theorem specialTest_pr {den left right : α → Int} (hf : FacePR f)
    (hd : Primrec den) (ha : Primrec left) (hr : Primrec right) (hl : TemplatePR l) :
    Primrec (fun z => specialTest (f z) (den z) (left z) (right z) (l z)) :=
  Primrec.and.comp (Primrec.eq.comp hf.m (Primrec.const 0)).decide
    (Primrec.or.comp (jointTest_pr hf hl hl (zeroRows_pr.comp hf.s))
      (jointTest_pr hf hl hl (gapRows_pr hf.s hd ha hr)))

theorem regularTest_pr {den left right : α → Int} (hf : FacePR f) (hb : Primrec₂ b)
    (hd : Primrec den) (ha : Primrec left) (hr : Primrec right) :
    Primrec (fun z => regularTest (f z) (b z) (den z) (left z) (right z)) := by
  unfold regularTest
  apply templateScan_pr hf.p hf.q (faceLimit_pr hf)
  intro γ _ g l hg hl
  have fg := hf.pull hg
  apply Primrec.and.comp
  · exact lateralTest_pr fg (pull hb hg) (Primrec.const 1) hl
  · apply Primrec.or.comp
    · exact specialTest_pr fg (hd.comp hg) (ha.comp hg) (hr.comp hg) hl
    · apply templateScan_pr fg.p fg.q (faceLimit_pr fg)
      intro δ _ h m hh hm
      have root := hg.comp hh
      exact Primrec.and.comp
        (lateralTest_pr (hf.pull root) (pull hb root) (Primrec.const (-1)) hm)
        (jointTest_pr (hf.pull root) (hl.pull hh) hm (Primrec.const []))

end Arena.Finite
