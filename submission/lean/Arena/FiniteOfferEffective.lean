import Arena.FiniteOffer
import Arena.FiniteScreen

/-! Primitive-recursive verification of periodic reverse offers. -/

namespace Arena.Finite

open Arena.Point

variable {α β : Type} [Primcodable α] [Primcodable β]

theorem budget_pr : Primrec₂ (@budget β) :=
  Primrec.nat_mul.comp (Primrec.succ.comp (Primrec.list_length.comp Primrec.fst))
    (Primrec.succ.comp Primrec.snd)

theorem negSite_pr : Primrec neg :=
  (neg_pr.comp Primrec.fst).pair (neg_pr.comp Primrec.snd)

theorem implies_pr {P Q : α → Prop} (hp : PrimrecPred P) (hq : PrimrecPred Q) :
    PrimrecPred (fun z => P z → Q z) :=
  (hp.not.or hq).of_eq (fun _ => or_iff_not_imp_left.trans (by simp))

theorem blocked_pr {p q : α → Nat} {X Y : α → Site} {i h l : α → Field} {x : α → Site}
    (hp : Primrec p) (hq : Primrec q) (hX : Primrec X) (hY : Primrec Y)
    (hi : Primrec₂ i) (hh : Primrec₂ h) (hl : Primrec₂ l) (hx : Primrec x) :
    Primrec₂ (fun z => blocked (p z) (q z) (X z) (Y z) (i z) (h z) (l z) (x z)) := by
  have u := repOf_pr hp hq hx
  have v : Primrec (fun z : α × Site => repOf (p z.1) (q z.1) z.2) :=
    repOf_pr (hp.comp Primrec.fst) (hq.comp Primrec.fst) Primrec.snd
  have delta {W : α → Site} (hW : Primrec W) :
      Primrec (fun z : α × Site => projection (W z.1) z.2 - projection (W z.1) (x z.1)) :=
    sub_pr.comp (projection_pr.comp (hW.comp Primrec.fst) Primrec.snd)
      ((projection_pr.comp hW hx).comp Primrec.fst)
  have a := add_pr.comp (cast_pr.comp ((hh.comp Primrec.id u).comp Primrec.fst)) (delta hY)
  have d := add_pr.comp (cast_pr.comp ((hl.comp Primrec.id u).comp Primrec.fst)) (delta hX)
  have hv := cast_pr.comp (hh.comp Primrec.fst v)
  have lv := cast_pr.comp (hl.comp Primrec.fst v)
  exact Primrec.ite ((Primrec.eq.comp (hi.comp Primrec.fst v) (Primrec.const 1)).and
    ((le_pr.comp a hv).and (implies_pr (Primrec.eq.comp a hv) (le_pr.comp lv d))))
    (Primrec.const 0) (Primrec.const 1)

theorem side_pr {b : α → Field} {p q : α → Nat} {X Y : α → Site} {i h l : α → Field}
    (hb : Primrec₂ b) (hp : Primrec p) (hq : Primrec q) (hX : Primrec X) (hY : Primrec Y)
    (hi : Primrec₂ i) (hh : Primrec₂ h) (hl : Primrec₂ l) :
    Primrec (fun z => side (b z) (p z) (q z) (X z) (Y z) (i z) (h z) (l z)) := by
  unfold side
  apply Primrec.list_all (residuesBox_pr.comp hp hq)
  unfold Primrec₂
  have bad : Primrec₂ (fun z : α × Site =>
      blocked (p z.1) (q z.1) (X z.1) (Y z.1) (i z.1) (h z.1) (l z.1) z.2) :=
    blocked_pr (hp.comp Primrec.fst) (hq.comp Primrec.fst)
      (hX.comp Primrec.fst) (hY.comp Primrec.fst)
      (weaken hi) (weaken hh) (weaken hl) Primrec.snd
  have mask := periodicLabels_pr hp hq hi
  exact (implies_pr (Primrec.eq.comp mask (Primrec.const 1)) (Primrec.nat_le.comp
    (Primrec.nat_add.comp hb (incoming_pr bad Primrec.snd)) (Primrec.const 3))).decide

theorem sideTest_pr {b : α → Field} {p q : α → Nat} {X Y : α → Site} {i h : α → Field}
    (hb : Primrec₂ b) (hp : Primrec p) (hq : Primrec q) (hX : Primrec X) (hY : Primrec Y)
    (hi : Primrec₂ i) (hh : Primrec₂ h) :
    Primrec (fun z => sideTest (b z) (p z) (q z) (X z) (Y z) (i z) (h z)) := by
  have s := residuesBox_pr.comp hp hq
  unfold sideTest
  apply anyLabel_pr (budget_pr.comp s (radius_pr.comp hX)) s
  exact side_pr (weaken hb) (hp.comp Primrec.fst) (hq.comp Primrec.fst)
    (hX.comp Primrec.fst) (hY.comp Primrec.fst) (weaken hi) (weaken hh)
    (pull lookup_pr Primrec.snd)

theorem offerTest_pr {b : α → Field} {p q : α → Nat} {X Y : α → Site} {dual : α → Bool}
    (hb : Primrec₂ b) (hp : Primrec p) (hq : Primrec q) (hX : Primrec X) (hY : Primrec Y)
    (hd : Primrec dual) :
    Primrec (fun z => offerTest (b z) (p z) (q z) (X z) (Y z) (dual z)) := by
  have s := residuesBox_pr.comp hp hq
  unfold offerTest
  apply anyLabel_pr (Primrec.const 1) s
  unfold Primrec₂
  apply Primrec.and.comp
  · have hi : Primrec₂ (fun z : α × Table => periodicLabels (p z.1) (q z.1) (lookup z.2)) :=
      periodicLabels_pr (hp.comp Primrec.fst) (hq.comp Primrec.fst) (pull lookup_pr Primrec.snd)
    exact Primrec.list_any (s.comp Primrec.fst) (Primrec.eq.comp₂ hi (Primrec₂.const 1)).decide
  · apply anyLabel_pr ((budget_pr.comp s (radius_pr.comp hY)).comp Primrec.fst) (s.comp Primrec.fst)
    unfold Primrec₂
    have root : Primrec (fun z : (α × Table) × Table => z.1.1) := Primrec.fst.comp Primrec.fst
    have check {W : α → Site} (hw : Primrec W) :
        Primrec (fun z : (α × Table) × Table => sideTest (b z.1.1) (p z.1.1) (q z.1.1)
          (W z.1.1) (Y z.1.1) (lookup z.1.2) (lookup z.2)) :=
      sideTest_pr (pull hb root) (hp.comp root) (hq.comp root) (hw.comp root) (hY.comp root)
        (pull lookup_pr (Primrec.snd.comp Primrec.fst)) (pull lookup_pr Primrec.snd)
    exact Primrec.and.comp (check hX) (Primrec.or.comp (Primrec.not.comp (hd.comp root))
      (check (negSite_pr.comp hX)))

end Arena.Finite
