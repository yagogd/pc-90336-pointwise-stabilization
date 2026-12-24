import Arena.PointCodesEffective

/-! Primitive-recursive quantification over polygons and segments.
The only external parameters are primitive-recursive tests of faces,
pairs of adjacent faces, and segment endpoints. -/
namespace Arena.Point

open Arena.Slope Arena.Finite

variable {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]
variable {p q R : α → Nat} {f g : α → Face} {V : α → List Site} {hi : α → Bool}
variable {F : α → FaceCheck} {C : α → PairCheck} {S : α → SideCheck}

def FaceFamily (F : α → FaceCheck) : Prop :=
  ∀ {β : Type} [Primcodable β] {s : β → α} {f : β → Face},
    Primrec s → FacePR f → Primrec (fun z => F (s z) (f z))

def PairFamily (C : α → PairCheck) : Prop :=
  ∀ {β : Type} [Primcodable β] {s : β → α} {f g : β → Face} {v : β → Site} {hi : β → Bool},
    Primrec s → FacePR f → FacePR g → Primrec v → Primrec hi →
      Primrec (fun z => C (s z) (f z) (g z) (v z) (hi z))

def SideFamily (S : α → SideCheck) : Prop :=
  ∀ {β : Type} [Primcodable β] {s : β → α} {f : β → Face} {hi : β → Bool},
    Primrec s → FacePR f → Primrec hi → Primrec (fun z => S (s z) (f z) (hi z))

theorem choices_pr : Primrec choices := by
  let step := fun (_ : List Site) (a : Site × List (List Site)) =>
    a.2 ++ a.2.map (a.1 :: ·)
  have st : Primrec₂ step := by
    unfold Primrec₂ step
    apply Primrec.list_append.comp (Primrec.snd.comp Primrec.snd)
    apply Primrec.list_map (Primrec.snd.comp Primrec.snd)
    exact Primrec.list_cons.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd
  exact Primrec.list_foldr Primrec.id (Primrec.const [[]]) st

theorem options_pr : Primrec options :=
  choices_pr.comp (list_filter_pr fortSquare_pr
    (Primrec.nat_le.comp (radius_pr.comp Primrec.snd) Primrec.fst).decide)

theorem planeTest_pr : Primrec planeTest := by
  unfold planeTest
  apply Primrec.and.comp
  · exact Primrec.list_any Primrec.id (Primrec.eq.comp Primrec.snd (Primrec.const O)).decide
  · apply Primrec.list_any Primrec.id
    unfold Primrec₂
    apply Primrec.list_any Primrec.fst
    exact (Primrec.eq.comp
      (determinant_pr.comp (Primrec.snd.comp Primrec.fst) Primrec.snd) (Primrec.const 0)).not.decide

theorem rimTest_pr (hv : Primrec V) (hf : FacePR f) (hi' : Primrec hi) :
    Primrec (fun z => rimTest (V z) (f z) (hi z)) :=
  Primrec.list_any hv (atEnd_pr (hf.pull Primrec.fst) Primrec.snd (hi'.comp Primrec.fst))

theorem facetTest_pr (hv : Primrec V) (hf : FacePR f) :
    Primrec (fun z => facetTest (V z) (f z)) := by
  have t : Primrec (fun z : α × Site => dot z.2 (f z.1).t) :=
    dot_pr.comp Primrec.snd (hf.t.comp Primrec.fst)
  have s : Primrec (fun z : α × Site => dot z.2 (f z.1).s) :=
    dot_pr.comp Primrec.snd (hf.s.comp Primrec.fst)
  have row := implies_pr (Primrec.eq.comp t (hf.m.comp Primrec.fst))
    ((le_pr.comp (hf.lo.comp Primrec.fst) s).and (le_pr.comp s (hf.hi.comp Primrec.fst)))
  exact Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (Primrec.list_all hv (le_pr.comp t (hf.m.comp Primrec.fst)).decide)
    (Primrec.list_all hv row.decide))
    (rimTest_pr hv hf (Primrec.const false))) (rimTest_pr hv hf (Primrec.const true))

theorem usable_pr (hp : Primrec p) (hq : Primrec q) (hr : Primrec R)
    (hv : Primrec V) (hf : FacePR f) :
    Primrec (fun z => usable (p z) (q z) (R z) (V z) (f z)) :=
  Primrec.and.comp (Primrec.and.comp (frame_pr hp hq hf)
    (shortTest_pr hr hf)) (facetTest_pr hv hf)

theorem checkFaces_pr (hp : Primrec p) (hq : Primrec q) (hr : Primrec R)
    (hv : Primrec V) (face : FaceFamily F) :
    Primrec (fun z => checkFaces (p z) (q z) (R z) (V z) (F z)) := by
  unfold checkFaces
  apply Primrec.list_all (quadList_pr.comp hr)
  unfold Primrec₂
  have hf : FacePR (fun z : α × Quad => readQuad (p z.1) (q z.1) z.2) :=
    readQuad_pr (hp.comp Primrec.fst) (hq.comp Primrec.fst) Primrec.snd
  exact whenTrue_pr.comp (usable_pr (hp.comp Primrec.fst) (hq.comp Primrec.fst)
    (hr.comp Primrec.fst) (hv.comp Primrec.fst) hf) (face Primrec.fst hf)

theorem cornerScan_pr (hp : Primrec p) (hq : Primrec q) (hr : Primrec R)
    (hv : Primrec V) (corners : PairFamily C) :
    Primrec (fun z => cornerScan (p z) (q z) (R z) (V z) (C z)) := by
  unfold cornerScan
  apply checkFaces_pr hp hq hr hv
  intro γ _ s f hs hf
  apply checkFaces_pr (hp.comp hs) (hq.comp hs) (hr.comp hs) (hv.comp hs)
  intro δ _ t g ht hg
  have root := hs.comp ht
  apply Primrec.list_all (hv.comp root)
  unfold Primrec₂
  apply Primrec.list_all (Primrec.const [false,true])
  unfold Primrec₂
  have back : Primrec (fun z : (δ × Site) × Bool => z.1.1) := Primrec.fst.comp Primrec.fst
  have first := hf.pull (ht.comp back)
  have second := hg.pull back
  exact whenTrue_pr.comp (incident_pr first second (Primrec.snd.comp Primrec.fst) Primrec.snd)
    (corners (root.comp back) first second (Primrec.snd.comp Primrec.fst) Primrec.snd)

theorem polygonScan_pr (hp : Primrec p) (hq : Primrec q) (hr : Primrec R)
    (face : FaceFamily F) (corners : PairFamily C) :
    Primrec (fun z => polygonScan (p z) (q z) (R z) (F z) (C z)) := by
  unfold polygonScan
  apply Primrec.list_any (options_pr.comp hr)
  unfold Primrec₂
  apply Primrec.and.comp
  · apply Primrec.and.comp (planeTest_pr.comp Primrec.snd)
    apply checkFaces_pr (hp.comp Primrec.fst) (hq.comp Primrec.fst) (hr.comp Primrec.fst) Primrec.snd
    exact fun hs hf => face (Primrec.fst.comp hs) hf
  · apply cornerScan_pr (hp.comp Primrec.fst) (hq.comp Primrec.fst) (hr.comp Primrec.fst) Primrec.snd
    exact fun hs hf hg hv hhi => corners (Primrec.fst.comp hs) hf hg hv hhi

theorem segTest_pr (hp : Primrec p) (hq : Primrec q) (hr : Primrec R) (hf : FacePR f) :
    Primrec (fun z => segTest (p z) (q z) (R z) (f z)) := by
  unfold segTest
  apply Primrec.and.comp
  · apply Primrec.and.comp (frame_pr hp hq hf)
    exact ((Primrec.nat_le.comp (radius_pr.comp hf.t) hr).and
      ((Primrec.nat_le.comp (radius_pr.comp hf.s) (Primrec.succ.comp (radius_pr.comp hf.t))).and
        ((Primrec.eq.comp hf.m (Primrec.const 0)).and
          ((le_pr.comp hf.lo (Primrec.const 0)).and (le_pr.comp (Primrec.const 0) hf.hi))))).decide
  · apply Primrec.list_all (Primrec.const [false,true])
    exact (Primrec.nat_le.comp
      (radius_pr.comp (segSlope_pr (hf.pull Primrec.fst) Primrec.snd)) (hr.comp Primrec.fst)).decide

theorem segmentScan_pr (hp : Primrec p) (hq : Primrec q) (hr : Primrec R)
    (face : FaceFamily F) (sides : SideFamily S) :
    Primrec (fun z => segmentScan (p z) (q z) (R z) (F z) (S z)) := by
  unfold segmentScan
  apply Primrec.list_any (quadList_pr.comp hr)
  unfold Primrec₂
  have hf : FacePR (fun z : α × Quad => readQuad (p z.1) (q z.1) z.2) :=
    readQuad_pr (hp.comp Primrec.fst) (hq.comp Primrec.fst) Primrec.snd
  exact Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (segTest_pr (hp.comp Primrec.fst) (hq.comp Primrec.fst) (hr.comp Primrec.fst) hf)
    (face Primrec.fst hf)) (face Primrec.fst (backFace_pr hf)))
    (Primrec.list_all (Primrec.const [false,true]) (sides (Primrec.fst.comp Primrec.fst)
      (hf.pull Primrec.fst) Primrec.snd))

end Arena.Point
