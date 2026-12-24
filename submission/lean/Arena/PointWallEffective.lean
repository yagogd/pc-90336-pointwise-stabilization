import Arena.PointWallTest
import Arena.FiniteGrowEffective
import Arena.FiniteAtlasEffective
import Arena.FiniteOfferEffective

/-! Primitive recursion for all three wall tests. The guessed search
radius is used both in the path test and in the clipping margin. -/
namespace Arena.Finite

variable {α : Type} [Primcodable α] {ns : α → List Site} {P Q D n : α → Nat}
  {X Y : α → Site} {M i A L : α → Int} {start zone stop : α → Region} {up : α → Bool}

theorem wallDepth_pr (hd : Primrec D) (hi : Primrec i) (ha : Primrec A) (hl : Primrec L) :
    Primrec (fun z => wallDepth (D z) (i z) (A z) (L z)) :=
  Primrec.succ.comp (Primrec.nat_add.comp (Primrec.nat_add.comp
    (Primrec.nat_add.comp hd (abs_pr.comp hi)) (abs_pr.comp ha)) (abs_pr.comp hl))

theorem routeAll_pr (hn : Primrec ns) (hp : Primrec P) (hq : Primrec Q)
    (hd : Primrec D) (ha : Primrec₂ start) (hz : Primrec₂ zone) (hs : Primrec₂ stop)
    (hy : Primrec Y) (hu : Primrec up) (ht : Primrec n) :
    Primrec (fun z => routeAll (ns z) (P z) (Q z) (D z) (start z) (zone z) (stop z)
      (Y z) (up z) (n z)) := by
  let root : (α × Site) × Site → α := fun z => z.1.1
  have hr : Primrec root := Primrec.fst.comp Primrec.fst
  have seed : Primrec₂ (fun (z : α × Site) (y : Site) =>
      zone z.1 y && pathEnd (stop z.1) (Y z.1) (up z.1) z.2 y) :=
    Primrec.and.comp (hz.comp hr Primrec.snd) (Primrec.or.comp (hs.comp hr Primrec.snd)
      (Primrec.and.comp (hu.comp hr) (lt_pr.comp
        (projection_pr.comp (hy.comp hr) (Primrec.snd.comp Primrec.fst))
        (projection_pr.comp (hy.comp hr) Primrec.snd)).decide))
  apply atlasAll_pr hn hp hq (Primrec.nat_add.comp hd (Primrec.nat_mul.comp
    (atlasSize_pr.comp hn) ht))
  exact Primrec.or.comp (Primrec.not.comp ha) (growTest_pr (Primrec.const 3) seed
    (hz.comp hr Primrec.snd) Primrec.snd (ht.comp Primrec.fst))

theorem drainTest_pr (hn : Primrec ns) (hp : Primrec P) (hq : Primrec Q)
    (hd : Primrec D) (hlo : Primrec₂ zone) (hX : Primrec X) (hY : Primrec Y)
    (hm : Primrec M) (ht : Primrec n) :
    Primrec (fun z => drainTest (ns z) (P z) (Q z) (D z) (zone z)
      (X z) (Y z) (M z) (n z)) := by
  have names := Primrec.list_cons.comp hX (Primrec.list_cons.comp hY hn)
  have cut := wallDepth_pr hd hm hm hm
  exact Primrec.and.comp (atlasAll_pr names hp hq cut (Primrec.or.comp (Primrec.not.comp hlo)
    (le_pr.comp (projection_pr.comp (hX.comp Primrec.fst) Primrec.snd)
      (hm.comp Primrec.fst)).decide))
    (routeAll_pr names hp hq cut (Primrec.and.comp hlo
      (lt_pr.comp (hm.comp Primrec.fst) (projection_pr.comp (hY.comp Primrec.fst) Primrec.snd)).decide)
      hlo (Primrec.const false) (negSite_pr.comp hY) (Primrec.const true) ht)

theorem passageTest_pr (hn : Primrec ns) (hp : Primrec P) (hq : Primrec Q)
    (hd : Primrec D) (hhi : Primrec₂ zone) (hX : Primrec X) (hY : Primrec Y)
    (hi : Primrec i) (ha : Primrec A) (hl : Primrec L) (ht : Primrec n)
    (hu : Primrec up) :
    Primrec (fun z => passageTest (ns z) (P z) (Q z) (D z) (zone z)
      (X z) (Y z) (i z) (A z) (L z) (n z) (up z)) := by
  have names := Primrec.list_cons.comp hX (Primrec.list_cons.comp hY hn)
  have cut := wallDepth_pr hd hi ha hl
  have test {w : α → Int} (hw : Primrec w) :
      Primrec₂ (fun z x => zone z x && decide (w z ≤ projection (Y z) x)) :=
    Primrec.and.comp hhi (le_pr.comp (hw.comp Primrec.fst)
      (projection_pr.comp (hY.comp Primrec.fst) Primrec.snd)).decide
  exact routeAll_pr names hp hq cut (test hl) (test ha)
    (le_pr.comp (projection_pr.comp (hX.comp Primrec.fst) Primrec.snd)
      (hi.comp Primrec.fst)).decide hY hu ht

theorem spillTest_pr (hn : Primrec ns) (hp : Primrec P) (hq : Primrec Q)
    (hd : Primrec D) (hhi : Primrec₂ zone) (hX : Primrec X) (hY : Primrec Y)
    (hi : Primrec i) (ha : Primrec A) (hl : Primrec L) (ht : Primrec n) :
    Primrec (fun z => spillTest (ns z) (P z) (Q z) (D z) (zone z)
      (X z) (Y z) (i z) (A z) (L z) (n z)) :=
  passageTest_pr hn hp hq hd hhi hX hY hi ha hl ht (Primrec.const true)

theorem crossTest_pr (hn : Primrec ns) (hp : Primrec P) (hq : Primrec Q)
    (hd : Primrec D) (hhi : Primrec₂ zone) (hX : Primrec X) (hY : Primrec Y)
    (hi : Primrec i) (ha : Primrec A) (hl : Primrec L) (ht : Primrec n) :
    Primrec (fun z => crossTest (ns z) (P z) (Q z) (D z) (zone z)
      (X z) (Y z) (i z) (A z) (L z) (n z)) :=
  passageTest_pr hn hp hq hd hhi hX hY hi ha hl ht (Primrec.const false)

#print axioms drainTest_pr
#print axioms spillTest_pr
#print axioms crossTest_pr

end Arena.Finite
