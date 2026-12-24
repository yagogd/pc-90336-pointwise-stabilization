import Arena.FiniteMaskTest
import Arena.FiniteAtlasEffective
import Arena.FiniteOfferEffective
import Arena.FinitePhaseEffective

/-! Primitive-recursive verification of the full mask test. Inputs can
be any uniformly primitive-recursive family of signed and Boolean fields.
The hypotheses on their periods are used only by the correctness proof. -/

namespace Arena.Finite

variable {α β : Type} [Primcodable α] [Primcodable β] {A B req U : α → Region}
  {c : α → Signed} {ns ms ys : α → List Site} {p q D r R M L W : α → Nat}

theorem pullRegion (ha : Primrec₂ A) {f : β → α} (hf : Primrec f) :
    Primrec₂ (fun z => A (f z)) :=
  ha.comp₂ (hf.comp₂ Primrec₂.left) Primrec₂.right

theorem weakenRegion (ha : Primrec₂ A) : Primrec₂ (fun z : α × β => A z.1) :=
  pullRegion ha Primrec.fst

namespace Mask

theorem masks_pr : Primrec masks := by
  let step := fun (_ : List Site) (z : Site × List (List Site)) =>
    z.2 ++ z.2.map (List.cons z.1)
  have h : Primrec₂ step := by
    unfold Primrec₂ step
    apply Primrec.list_append.comp (Primrec.snd.comp Primrec.snd)
    apply Primrec.list_map (Primrec.snd.comp Primrec.snd)
    exact Primrec.list_cons.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd
  exact Primrec.list_foldr Primrec.id (Primrec.const [[]]) h

theorem basis_pr : Primrec₂ basis :=
  Primrec.list_cons.comp (Primrec.const (E O))
    (Primrec.list_cons.comp (Primrec.const (N O)) Primrec.list_append)

theorem depth_pr : Primrec₂ depth := Primrec.succ.comp Primrec.nat_add

theorem size_pr : Primrec₂ size := atlasSize_pr.comp basis_pr

theorem lineWidth_pr : Primrec₂ lineWidth := Primrec.nat_add.comp Primrec.nat_mul Primrec.fst

theorem width_pr (hn : Primrec ns) (hm : Primrec ms) (hr : Primrec r) :
    Primrec (fun z => Mask.width (ns z) (ms z) (r z)) :=
  lineWidth_pr.comp (size_pr.comp hn hm) hr

theorem enter_pr (hn : Primrec ns) (hm : Primrec ms) (hd : Primrec D) (hr : Primrec r) :
    Primrec (fun z => enter (ns z) (ms z) (D z) (r z)) := by
  have a := size_pr.comp hn hm
  have b := width_pr hn hm hr
  have x := Primrec.nat_add.comp (Primrec.nat_add.comp
    (Primrec.nat_add.comp b a) (depth_pr.comp hd hr)) (Primrec.nat_mul.comp a a)
  exact Primrec.nat_add.comp (Primrec.succ.comp
    (Primrec.nat_mul.comp a (Primrec.nat_mul.comp (Primrec.nat_add.comp a a) x))) a

theorem collarCount_pr : Primrec₂ collarCount :=
  Primrec.list_length.comp (masks_pr.comp (fortSquare_pr.comp
    (Primrec.nat_mul.comp (Primrec.nat_add.comp Primrec.fst Primrec.fst)
      (Primrec.nat_add.comp (Primrec.nat_add.comp Primrec.snd Primrec.fst) Primrec.fst))))

theorem ceiling_pr (hl : Primrec L) (hw : Primrec W) (hp : Primrec p) (hM : Primrec M) :
    Primrec (fun z => ceiling (L z) (W z) (p z) (M z)) :=
  Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.nat_add.comp hM
    (collarCount_pr.comp hl hw)) hp) (Primrec.nat_mul.comp hl hl)

theorem horizon_pr (hn : Primrec ns) (hm : Primrec ms) (hp : Primrec p)
    (hq : Primrec q) (hd : Primrec D) (hr : Primrec r) (hM : Primrec M) :
    Primrec (fun z => horizon (ns z) (ms z) (p z) (q z) (D z) (r z) (M z)) := by
  have a := size_pr.comp hn hm
  have b := atlasBound_pr (basis_pr.comp hn hm) hp hq (depth_pr.comp hd hr)
  have top := ceiling_pr a (width_pr hn hm hr) (Primrec.nat_mul.comp hp hq) hM
  exact Primrec.nat_add.comp (Primrec.nat_add.comp b hr)
    (Primrec.nat_mul.comp (Primrec.nat_add.comp a a) (Primrec.nat_add.comp hr top))

theorem bound_pr (hn : Primrec ns) (hm : Primrec ms) (hp : Primrec p)
    (hq : Primrec q) (hd : Primrec D) (hr : Primrec r) :
    Primrec (fun z => bound (ns z) (ms z) (p z) (q z) (D z) (r z)) := by
  have a := enter_pr hn hm hd hr
  have b := horizon_pr hn hm hp hq hd hr a
  have protectedBit := Primrec.succ.comp (Primrec.nat_add.comp a
    (Primrec.nat_mul.comp (size_pr.comp hn hm) (Primrec.nat_mul.comp b b)))
  have d := horizon_pr hn hm hp hq hd hr protectedBit
  exact Primrec.nat_mul.comp d d

theorem exceptionsTest_pr (hm : Primrec ms) (hr : Primrec r) :
    Primrec₂ (fun z => exceptionsTest (ms z) (r z)) := by
  unfold Primrec₂ exceptionsTest
  apply Primrec.or.comp (Primrec.nat_le.comp (radius_pr.comp Primrec.snd)
    (hr.comp Primrec.fst)).decide
  apply Primrec.list_any (hm.comp Primrec.fst)
  exact ((Primrec.eq.comp Primrec.snd (Primrec.const O)).not.and
    (Primrec.nat_le.comp (abs_pr.comp
      (projection_pr.comp Primrec.snd (Primrec.snd.comp Primrec.fst)))
      (hr.comp (Primrec.fst.comp Primrec.fst)))).decide

theorem paint_pr (hb : Primrec₂ B) (hR : Primrec R) (hy : Primrec ys) :
    Primrec₂ (fun z => paint (B z) (R z) (ys z)) :=
  Primrec.ite (Primrec.nat_le.comp (radius_pr.comp Primrec.snd) (hR.comp Primrec.fst))
    (mem_pr.comp Primrec.snd (hy.comp Primrec.fst)).decide hb

theorem misses_pr (hu : Primrec₂ U) : Primrec₂ (fun z => misses (U z)) :=
  Primrec.cond hu (Primrec.const 0) (Primrec.const 1)

theorem checks_pr (hc : Primrec₂ c) (ha : Primrec₂ A) (hb : Primrec₂ B)
    (hm : Primrec ms) (hr : Primrec r) (hu : Primrec₂ U) :
    Primrec₂ (fun z => checks (c z) (A z) (B z) (ms z) (r z) (U z)) := by
  have step : Primrec₂ (fun z => incoming (misses (U z))) :=
    incoming_pr (weaken (misses_pr hu)) Primrec.snd
  have ok := (implies_pr (Primrec.eq.comp hu (Primrec.const true))
    ((Primrec.eq.comp ha (Primrec.const true)).not.and
      (le_pr.comp (add_pr.comp hc (cast_pr.comp step)) (Primrec.const 3)))).decide
  exact Primrec.and.comp ok (Primrec.or.comp (exceptionsTest_pr hm hr)
    (Primrec.eq.comp hu hb).decide)

theorem trial_pr (hn : Primrec ns) (hp : Primrec p) (hq : Primrec q) (hd : Primrec D)
    (hc : Primrec₂ c) (ha : Primrec₂ A) (hb : Primrec₂ B) (hw : Primrec₂ req)
    (hm : Primrec ms) (hr : Primrec r) (hR : Primrec R) (hy : Primrec ys) :
    Primrec (fun z => trial (ns z) (p z) (q z) (D z) (c z)
      (A z) (B z) (req z) (ms z) (r z) (R z) (ys z)) := by
  have hv := basis_pr.comp hn hm
  have watchD := Primrec.succ.comp (Primrec.nat_add.comp (Primrec.nat_add.comp hd hr) hR)
  have hu := paint_pr hb hR hy
  have mark : Primrec₂ (fun z x => paint (B z) (R z) (ys z) x && req z x) :=
    Primrec.and.comp hu hw
  exact Primrec.and.comp (Primrec.list_any
    (fortSquare_pr.comp (atlasBound_pr hv hp hq watchD)) mark)
    (atlasAll_pr hv hp hq (Primrec.nat_add.comp watchD (atlasSize_pr.comp hv))
      (checks_pr hc ha hb hm hr hu))

end Mask

theorem maskRequestTest_pr (hn : Primrec ns) (hp : Primrec p) (hq : Primrec q)
    (hd : Primrec D) (hc : Primrec₂ c) (ha : Primrec₂ A) (hb : Primrec₂ B)
    (hw : Primrec₂ req) (hm : Primrec ms) (hr : Primrec r) :
    Primrec (fun z => maskRequestTest (ns z) (p z) (q z) (D z) (c z)
      (A z) (B z) (req z) (ms z) (r z)) := by
  have size := Mask.bound_pr hn hm hp hq hd hr
  unfold maskRequestTest
  apply Primrec.list_any (Mask.masks_pr.comp (fortSquare_pr.comp size))
  exact Mask.trial_pr (hn.comp Primrec.fst) (hp.comp Primrec.fst) (hq.comp Primrec.fst)
    (hd.comp Primrec.fst) (weakenSigned hc) (weakenRegion ha) (weakenRegion hb) (weakenRegion hw)
    (hm.comp Primrec.fst) (hr.comp Primrec.fst) (size.comp Primrec.fst) Primrec.snd

theorem maskChangeTest_pr (hn : Primrec ns) (hp : Primrec p) (hq : Primrec q)
    (hd : Primrec D) (hc : Primrec₂ c) (ha : Primrec₂ A) (hb : Primrec₂ B)
    (hm : Primrec ms) (hr : Primrec r) :
    Primrec (fun z => maskChangeTest (ns z) (p z) (q z) (D z) (c z) (A z) (B z) (ms z) (r z)) :=
  maskRequestTest_pr hn hp hq hd hc ha hb (Primrec₂.const true) hm hr

#print axioms maskRequestTest_pr
#print axioms maskChangeTest_pr

end Arena.Finite
