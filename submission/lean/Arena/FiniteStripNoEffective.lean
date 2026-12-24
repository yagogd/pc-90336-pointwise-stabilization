import Arena.FiniteStripNo
import Arena.FinitePinsTestEffective
import Arena.PointStripDone

/-! Effective one-dimensional branch of the rejection procedure. The
soundness theorem has no geometric promise. Completeness is conditional
on the nontrivial segment case, as needed for the search by cases. -/

namespace Arena.Finite

open Slope Point

set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000

variable {α : Type} [Primcodable α] {b a : α → Field} {xs : α → Table} {h c : α → Signed}
  {p q P Q D r N : α → Nat} {ns V : α → List Site} {X Y : α → Site} {A : α → Region}

theorem lastStripTest_pr {w : α → LastStripCode}
    (hn : Primrec ns) (hp : Primrec p) (hq : Primrec q) (hd : Primrec D) (hc : Primrec₂ c)
    (ha : Primrec₂ A) (hX : Primrec X) (hY : Primrec Y) (hN : Primrec N) (hw : Primrec w) :
    Primrec (fun z => lastStripTest (ns z) (p z) (q z) (D z) (c z) (A z)
      (X z) (Y z) (N z) (w z)) := by
  have t := Primrec.snd.comp hw
  have u := Primrec.snd.comp t
  have v := Primrec.snd.comp u
  have s := Primrec.snd.comp v
  exact stripTest_pr hn hp hq hd hc ha hX hY hN (Primrec.fst.comp hw)
    (Primrec.fst.comp t) (Primrec.fst.comp u) (Primrec.fst.comp v)
    (Primrec.fst.comp s) (Primrec.snd.comp s)

theorem extraSeeds_pr (ha : Primrec₂ A) (hY : Primrec Y) (hN : Primrec N) :
    Primrec₂ (fun z => extraSeeds (A z) (Y z) (N z)) :=
  Primrec.or.comp ha (lt_pr.comp (cast_pr.comp (hN.comp Primrec.fst))
    (projection_pr.comp (hY.comp Primrec.fst) Primrec.snd)).decide

theorem stripCap_pr (hp : Primrec p) (hq : Primrec q) (hr : Primrec r) (hY : Primrec Y) :
    Primrec (fun z => stripCap (p z) (q z) (r z) (Y z)) :=
  Primrec.nat_add.comp (Primrec.succ.comp hr) (Primrec.nat_mul.comp
    (Primrec.succ.comp (Primrec.list_length.comp (residuesBox_pr.comp hp hq)))
    (Primrec.succ.comp (radius_pr.comp hY)))

theorem readyTest_pr {w : α → ReadyCode} (hn : Primrec ns) (hp : Primrec p)
    (hq : Primrec q) (hd : Primrec D) (hc : Primrec₂ c) (hV : Primrec V)
    (hx : Primrec xs) (ha : Primrec₂ a) (hh : Primrec₂ h) (hw : Primrec w) :
    Primrec (fun z => readyTest (ns z) (p z) (q z) (D z) (c z) (V z)
      (xs z) (a z) (h z) (w z)) := by
  have hX := Primrec.fst.comp (Primrec.fst.comp hw)
  have hY := Primrec.snd.comp (Primrec.fst.comp hw)
  have hZ := negSite_pr.comp hY
  have t := Primrec.snd.comp hw
  have hP := Primrec.fst.comp (Primrec.fst.comp t)
  have hQ := Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp t))
  have hr := Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp t))
  have s := Primrec.snd.comp t
  have u := Primrec.snd.comp s
  have hA := saturatedRead_pr hx ha hh
  have hN := stripCap_pr hP hQ hr hY
  have valid := ((Primrec.nat_lt.comp (Primrec.const 0) hP).and
    ((Primrec.nat_lt.comp (Primrec.const 0) hQ).and
      (Primrec.eq.comp (det_pr.comp hX hY) (Primrec.const 0)).not)).decide
  have one := endTest_pr hn hp hq hd hc hV hX hY hP hQ hr (Primrec.fst.comp (Primrec.fst.comp s))
  have two := endTest_pr hn hp hq hd hc hV hX hZ hP hQ hr (Primrec.snd.comp (Primrec.fst.comp s))
  have top := shootTest_pr hn hp hq hd hc hA hY (Primrec.fst.comp (Primrec.fst.comp u))
  have bot := shootTest_pr hn hp hq hd hc (extraSeeds_pr hA hY hN) hZ
    (Primrec.snd.comp (Primrec.fst.comp u))
  have mid := lastStripTest_pr hn hp hq hd hc hA hX hY hN (Primrec.snd.comp u)
  exact Primrec.and.comp valid (Primrec.and.comp (saturationInside_pr hx ha hh hY hr)
    (Primrec.and.comp one (Primrec.and.comp two (Primrec.and.comp top (Primrec.and.comp bot mid)))))

theorem stripReject_pr {w : α → StripNoCode} (hb : Primrec₂ b) (hp : Primrec p)
    (hq : Primrec q) (hx : Primrec xs) (ha : Primrec₂ a) (hw : Primrec w) :
    Primrec (fun z => stripReject (b z) (p z) (q z) (xs z) (a z) (w z)) := by
  have hV := Primrec.fst.comp hw
  have hk := Primrec.fst.comp (Primrec.snd.comp hw)
  have u := Primrec.snd.comp (Primrec.snd.comp hw)
  have ht := Primrec.fst.comp u
  have hh := shapeRead_pr hV hk ht
  have last := readyTest_pr (shapeN_pr.comp hV ht) (shapeP_pr hp hk ht) (shapeQ_pr hq hk ht)
    (shapeD_pr.comp hV ht) (res_pr hb hh) hV hx ha hh (Primrec.snd.comp u)
  exact Primrec.and.comp (Primrec.nat_lt.comp (Primrec.const 0) hk).decide
    (Primrec.and.comp (clampTest_pr hx ha hh)
      (Primrec.and.comp (Primrec.not.comp (starTest_pr hb hx ha hh)) last))

def stripNoTest (z : Probe) (w : StripNoCode) : Bool :=
  stripReject (background z.1.1) (width z.1.1) (height z.1.1) z.1.2 (lookup z.2) w

theorem stripNoTest_iff (z : Probe) :
    StripNo (background z.1.1) z.1.2 (lookup z.2) ↔ ∃ w, stripNoTest z w = true :=
  stripReject_iff (Nat.succ_pos _) (Nat.succ_pos _) (background_axial z.1.1)

theorem stripNoTest_sound {z : Probe} {w : StripNoCode} (yes : stripNoTest z w = true) :
    ¬ Possible z :=
  ((stripNoTest_iff z).mpr ⟨w,yes⟩).sound

theorem stripNoTest_complete {z : Probe} {p q D : Nat} {d : Signed}
    (u : Setting (background z.1.1) p q D d) (thin : ¬ HasArea (background z.1.1) p q)
    (nonzero : ∃ v, Linked (background z.1.1) p q v ∧ v ≠ O) (no : ¬ Possible z) :
    ∃ w, stripNoTest z w = true :=
  (stripNoTest_iff z).mp (StripNo.complete u thin nonzero no)

theorem stripNoTest_pr : Primrec₂ stripNoTest := by
  have root : Primrec (fun z : Probe × StripNoCode => z.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  exact stripReject_pr (pull background_pr root) (width_pr.comp root) (height_pr.comp root)
    (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
    (pull lookup_pr (Primrec.snd.comp Primrec.fst)) Primrec.snd

#print axioms stripNoTest_sound
#print axioms stripNoTest_complete
#print axioms stripNoTest_pr

end Arena.Finite
