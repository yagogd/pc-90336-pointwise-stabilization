import Arena.PointScan
import Arena.FiniteFaceEffective
import Arena.FiniteOfferEffective

/-! Primitive recursion for face coordinates and bounded face codes. -/
namespace Arena.Point

open Arena.Slope Arena.Finite

variable {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]
variable {p q R : α → Nat} {f g : α → Face} {V : α → List Site} {hi : α → Bool}

theorem pairs_pr : Primrec₂ (@pairs β γ) := by
  unfold Primrec₂ pairs
  apply Primrec.list_flatMap Primrec.fst
  unfold Primrec₂
  apply Primrec.list_map (Primrec.snd.comp Primrec.fst)
  exact (Primrec.snd.comp Primrec.fst).pair Primrec.snd

theorem quadList_pr : Primrec quadList :=
  pairs_pr.comp (pairs_pr.comp (fortSquare_pr.comp Primrec.nat_double)
    (fortSquare_pr.comp (Primrec.succ.comp Primrec.nat_double)))
    (pairs_pr.comp fortSquare_pr fortSquare_pr)

theorem determinant_pr : Primrec₂ determinant :=
  sub_pr.comp
    (mul_pr.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
    (mul_pr.comp (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))

theorem orient_pr : Primrec orient :=
  Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const true))
    (Primrec.const (1:Int)) (Primrec.const (-1))

theorem endRate_pr (hf : FacePR f) (hi' : Primrec hi) :
    Primrec (fun z => EndRate (f z) (hi z)) :=
  Primrec.ite (Primrec.eq.comp hi' (Primrec.const true)) hf.hi hf.lo

theorem liftSlope_pr {v : α → Site} (hp : Primrec p) (hq : Primrec q) (hv : Primrec v) :
    Primrec (fun z => liftSlope (p z) (q z) (v z)) :=
  (mul_pr.comp (Primrec.fst.comp hv) (cast_pr.comp hq)).pair
    (mul_pr.comp (Primrec.snd.comp hv) (cast_pr.comp hp))

theorem axisZ_pr (hf : FacePR f) : Primrec (fun z => (f z).axisZ) :=
  liftSlope_pr hf.p hf.q hf.indexZ

theorem faceAxis_pr (hf : FacePR f) (hi' : Primrec hi) :
    Primrec (fun z => faceAxis (f z) (hi z)) :=
  liftSlope_pr hf.p hf.q (times_pr.comp (orient_pr.comp hi') (normal_pr.comp hf.t))

theorem segSlope_pr (hf : FacePR f) (hi' : Primrec hi) :
    Primrec (fun z => segSlope (f z) (hi z)) :=
  times_pr.comp (endRate_pr hf hi') (normal_pr.comp hf.t)

theorem backFace_pr (hf : FacePR f) : FacePR (fun z => backFace (f z)) :=
  ⟨hf.p,hf.q,negSite_pr.comp hf.t,negSite_pr.comp hf.s,hf.m,
    neg_pr.comp hf.hi,neg_pr.comp hf.lo⟩

theorem readQuad_pr {c : α → Quad} (hp : Primrec p) (hq : Primrec q) (hc : Primrec c) :
    FacePR (fun z => readQuad (p z) (q z) (c z)) := by
  have t := Primrec.fst.comp (Primrec.fst.comp hc)
  have s := Primrec.snd.comp (Primrec.fst.comp hc)
  have x := Primrec.fst.comp (Primrec.snd.comp hc)
  have y := Primrec.snd.comp (Primrec.snd.comp hc)
  have ok : PrimrecPred (fun z => ValidQuad (p z) (q z) (c z)) :=
    (Primrec.nat_lt.comp (Primrec.const 0) hp).and
      ((Primrec.nat_lt.comp (Primrec.const 0) hq).and
        ((Primrec.eq.comp (determinant_pr.comp t s) (Primrec.const 1)).and
          ((le_pr.comp (Primrec.const 0) (dot_pr.comp x t)).and
            (lt_pr.comp (dot_pr.comp x s) (dot_pr.comp y s)))))
  refine ⟨(Primrec.ite ok hp (Primrec.const dummyFace.p)).of_eq ?_,
    (Primrec.ite ok hq (Primrec.const dummyFace.q)).of_eq ?_,
    (Primrec.ite ok t (Primrec.const dummyFace.t)).of_eq ?_,
    (Primrec.ite ok s (Primrec.const dummyFace.s)).of_eq ?_,
    (Primrec.ite ok (dot_pr.comp x t) (Primrec.const dummyFace.m)).of_eq ?_,
    (Primrec.ite ok (dot_pr.comp x s) (Primrec.const dummyFace.lo)).of_eq ?_,
    (Primrec.ite ok (dot_pr.comp y s) (Primrec.const dummyFace.hi)).of_eq ?_⟩ <;>
    intro z <;> unfold readQuad <;> split <;> rfl

theorem frame_pr (hp : Primrec p) (hq : Primrec q) (hf : FacePR f) :
    Primrec (fun z => gridTest (p z) (q z) (f z)) :=
  ((Primrec.eq.comp hf.p hp).and (Primrec.eq.comp hf.q hq)).decide

theorem shortTest_pr (hr : Primrec R) (hf : FacePR f) :
    Primrec (fun z => shortTest (R z) (f z)) :=
  ((Primrec.nat_le.comp (radius_pr.comp hf.t) (Primrec.nat_double.comp hr)).and
    (Primrec.nat_le.comp (radius_pr.comp hf.s) (Primrec.succ.comp (radius_pr.comp hf.t)))).decide

theorem whenTrue_pr : Primrec₂ whenTrue :=
  Primrec.or.comp (Primrec.not.comp Primrec.fst) Primrec.snd

theorem atEnd_pr {v : α → Site} (hf : FacePR f) (hv : Primrec v) (hi' : Primrec hi) :
    Primrec (fun z => atEnd (f z) (v z) (hi z)) :=
  ((Primrec.eq.comp (dot_pr.comp hv hf.t) hf.m).and
    (Primrec.eq.comp (dot_pr.comp hv hf.s) (endRate_pr hf hi'))).decide

theorem incident_pr {v : α → Site} (hf : FacePR f) (hg : FacePR g)
    (hv : Primrec v) (hi' : Primrec hi) :
    Primrec (fun z => incident (f z) (g z) (v z) (hi z)) :=
  Primrec.and.comp (Primrec.and.comp (atEnd_pr hf hv hi')
    (atEnd_pr hg hv (Primrec.not.comp hi')))
    (lt_pr.comp (Primrec.const 0)
      (mul_pr.comp (orient_pr.comp hi') (determinant_pr.comp hf.t hg.t))).decide

end Arena.Point
