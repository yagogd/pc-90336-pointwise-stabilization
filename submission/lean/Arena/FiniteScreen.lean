import Arena.FiniteTables
import Arena.Partial

/-! Primitive recursion for the exact representative and half-plane tests.
The bounds and table scans use the given periods. The family parameters below
can include computed potentials as well as the original input. -/

namespace Arena.Finite

variable {α : Type} [Primcodable α]

theorem projection_pr : Primrec₂ projection :=
  add_pr.comp
    (mul_pr.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
    (mul_pr.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))

theorem badEdge_pr {n : α → Site} {a e : α → Nat} {u : α → Field} {x : α → Site}
    (hn : Primrec n) (ha : Primrec a) (he : Primrec e) (hu : Primrec₂ u) (hx : Primrec x) :
    Primrec₂ (fun z => badEdge (n z) (a z) (e z) (u z) (x z)) := by
  have proj := projection_pr.comp hn hx
  have val := hu.comp Primrec.id hx
  exact Primrec.ite
    (le_pr.comp (cast_pr.comp hu)
      (add_pr.comp (add_pr.comp (cast_pr.comp (val.comp Primrec.fst))
        (mul_pr.comp (cast_pr.comp (ha.comp Primrec.fst))
          (sub_pr.comp (projection_pr.comp (hn.comp Primrec.fst) Primrec.snd)
            (proj.comp Primrec.fst)))) (cast_pr.comp (he.comp Primrec.fst))))
    (Primrec.const 0) (Primrec.const 1)

theorem labelScale_pr : Primrec₂ labelScale :=
  Primrec.succ.comp₂ (Primrec.list_length.comp₂ residuesBox_pr)

theorem dirRadius_pr : Primrec₂ dirRadius :=
  Primrec.nat_mul.comp₂ (Primrec₂.const 4) labelScale_pr

theorem offerLimit_pr {p q : α → Nat} {n : α → Site} (hp : Primrec p)
    (hq : Primrec q) (hn : Primrec n) :
    Primrec (fun z => offerLimit (p z) (q z) (n z)) :=
  Primrec.nat_mul.comp (labelScale_pr.comp hp hq) (Primrec.succ.comp (radius_pr.comp hn))

theorem inspectOffers_pr {b : α → Field} {p q : α → Nat} {n : α → Site} {u : α → Field}
    (hb : Primrec₂ b) (hp : Primrec p) (hq : Primrec q) (hn : Primrec n) (hu : Primrec₂ u) :
    Primrec (fun z => inspectOffers (b z) (p z) (q z) (n z) (u z)) := by
  have box := residuesBox_pr.comp hp hq
  have hL := offerLimit_pr hp hq hn
  have hbad : Primrec₂ (fun z : α × Site => badEdge (n z.1) 1 0 (u z.1) z.2) :=
    badEdge_pr (hn.comp Primrec.fst) (Primrec.const 1) (Primrec.const 0)
      (weaken hu) Primrec.snd
  unfold inspectOffers
  apply Primrec.and.comp
  · exact Primrec.list_any box (Primrec.eq.comp₂ hu (Primrec₂.const 0)).decide
  · apply Primrec.list_all box
    unfold Primrec₂
    have low := Primrec.nat_lt.comp hu (hL.comp Primrec.fst)
    have quota := Primrec.nat_le.comp
      (Primrec.nat_add.comp hb (incoming_pr hbad Primrec.snd)) (Primrec.const 3)
    refine PrimrecPred.decide ((low.not.or quota).of_eq ?_)
    intro z
    exact or_iff_not_imp_left.trans (by simp)

theorem hasHalfFort_pr {b : α → Field} {p q : α → Nat} {n : α → Site}
    (hb : Primrec₂ b) (hp : Primrec p) (hq : Primrec q) (hn : Primrec n) :
    Primrec (fun z => hasHalfFort (b z) (p z) (q z) (n z)) := by
  unfold hasHalfFort
  apply anyLabel_pr (offerLimit_pr hp hq hn) (residuesBox_pr.comp hp hq)
  unfold Primrec₂
  exact inspectOffers_pr (weaken hb) (hp.comp Primrec.fst) (hq.comp Primrec.fst)
    (hn.comp Primrec.fst) (periodicLabels_pr (hp.comp Primrec.fst) (hq.comp Primrec.fst)
      (pull lookup_pr Primrec.snd))

theorem passesForts_pr {b : α → Field} {p q : α → Nat}
    (hb : Primrec₂ b) (hp : Primrec p) (hq : Primrec q) :
    Primrec (fun z => passesForts (b z) (p z) (q z)) := by
  unfold passesForts
  apply Primrec.list_all (fortSquare_pr.comp (dirRadius_pr.comp hp hq))
  unfold Primrec₂
  exact Primrec.or.comp (Primrec.eq.comp Primrec.snd (Primrec.const O)).decide
    (Primrec.not.comp (hasHalfFort_pr (weaken hb) (hp.comp Primrec.fst)
      (hq.comp Primrec.fst) Primrec.snd))

theorem residualTable_pr {b v : α → Field} (hb : Primrec₂ b) (hv : Primrec₂ v) :
    Primrec₂ (fun z => residualTable (b z) (v z)) :=
  Primrec.nat_sub.comp
    (Primrec.nat_add.comp hb (incoming_pr (weaken hv) Primrec.snd))
    (Primrec.nat_mul.comp (Primrec.const 4) hv)

theorem hasColdRow_pr {b : α → Field} {p q : α → Nat}
    (hb : Primrec₂ b) (hp : Primrec p) (hq : Primrec q) :
    Primrec (fun z => hasColdRow (b z) (p z) (q z)) := by
  unfold hasColdRow
  apply Primrec.list_any (Primrec.list_range.comp hq)
  unfold Primrec₂
  apply Primrec.list_all (Primrec.list_range.comp (hp.comp Primrec.fst))
  unfold Primrec₂
  exact (Primrec.nat_le.comp
    (hb.comp (Primrec.fst.comp Primrec.fst)
      ((cast_pr.comp Primrec.snd).pair (cast_pr.comp (Primrec.snd.comp Primrec.fst))))
    (Primrec.const 2)).decide

theorem reflect_pr {b : α → Field} (hb : Primrec₂ b) :
    Primrec₂ (fun z => reflect (b z)) :=
  hb.comp Primrec.fst ((Primrec.snd.comp Primrec.snd).pair (Primrec.fst.comp Primrec.snd))

theorem coldCheck_pr {b v : α → Field} {p q : α → Nat}
    (hb : Primrec₂ b) (hv : Primrec₂ v) (hp : Primrec p) (hq : Primrec q) :
    Primrec (fun z => coldCheck (b z) (v z) (p z) (q z)) := by
  have hr := residualTable_pr hb hv
  unfold coldCheck
  apply Primrec.and.comp
  · apply Primrec.list_all (residuesBox_pr.comp hp hq)
    unfold Primrec₂
    exact (Primrec.nat_le.comp (Primrec.nat_add.comp hb (incoming_pr (weaken hv) Primrec.snd))
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) hv) (Primrec.const 3))).decide
  · exact Primrec.or.comp (hasColdRow_pr hr hp hq) (hasColdRow_pr (reflect_pr hr) hq hp)

theorem goodRepresentative_pr {b v : α → Field} {p q : α → Nat}
    (hb : Primrec₂ b) (hv : Primrec₂ v) (hp : Primrec p) (hq : Primrec q) :
    Primrec (fun z => goodRepresentative (b z) (v z) (p z) (q z)) := by
  unfold goodRepresentative
  apply Primrec.and.comp
  · apply Primrec.list_all (residuesBox_pr.comp hp hq)
    unfold Primrec₂
    have lowCost := Primrec.nat_mul.comp (Primrec.const 4) hv
    have mid := Primrec.nat_add.comp hb (incoming_pr (weaken hv) Primrec.snd)
    exact ((Primrec.nat_le.comp lowCost mid).and
      (Primrec.nat_le.comp mid (Primrec.nat_add.comp lowCost (Primrec.const 3)))).decide
  · exact passesForts_pr (residualTable_pr hb hv) hp hq

theorem representativeTest_pr {b : α → Field} {p q : α → Nat}
    (hb : Primrec₂ b) (hp : Primrec p) (hq : Primrec q) :
    Primrec (fun z => representativeTest (b z) (p z) (q z)) := by
  unfold representativeTest
  apply anyLabel_pr (toll_pr.comp (Primrec.nat_add.comp hp hq) (Primrec.const 0))
    (residuesBox_pr.comp hp hq)
  unfold Primrec₂
  exact goodRepresentative_pr (weaken hb)
    (periodicLabels_pr (hp.comp Primrec.fst) (hq.comp Primrec.fst) (pull lookup_pr Primrec.snd))
    (hp.comp Primrec.fst) (hq.comp Primrec.fst)

end Arena.Finite

namespace Arena

open Arena.Finite

theorem fortTest_primrec : Primrec fortTest :=
  passesForts_pr background_pr width_pr height_pr

theorem coldTest_primrec : Primrec coldTest := by
  unfold coldTest
  apply anyLabel_pr (toll_pr.comp (Primrec.nat_add.comp width_pr height_pr) (Primrec.const 0))
    (residuesBox_pr.comp width_pr height_pr)
  unfold Primrec₂
  exact coldCheck_pr (weaken background_pr)
    (periodicLabels_pr (width_pr.comp Primrec.fst) (height_pr.comp Primrec.fst)
      (pull lookup_pr Primrec.snd)) (width_pr.comp Primrec.fst) (height_pr.comp Primrec.fst)

theorem pointTest_primrec : Primrec pointTest :=
  representativeTest_pr background_pr width_pr height_pr

/-- A primitive-recursive, three-valued screen. An inconclusive output
carries no verdict about explosion. -/
theorem screen_primrec : Primrec screen := by
  refine (Primrec.option_orElse.comp classifyHigh_primrec
    (Primrec.cond coldTest_primrec (Primrec.const (some false))
      (Primrec.cond pointTest_primrec (Primrec.const (some true)) (Primrec.const none)))).of_eq ?_
  intro a
  unfold screen
  cases classifyHigh a <;> cases coldTest a <;> cases pointTest a <;> rfl

theorem screen_computable : Computable screen := screen_primrec.to_comp

/-- The extension is required to be total on *all* encodings, but only
needs to be correct where the screen has not returned a verdict. -/
theorem screen_residual_iff :
    LevineProblem ↔ ∃ g : Input → Bool, Computable g ∧
      ∀ a, screen a = none → (g a = true ↔ WordExplosive (background a)) := by
  constructor
  · rintro ⟨d,h,c⟩
    exact ⟨d,h,fun a _ => c a⟩
  · rintro ⟨g,hg,hc⟩
    refine ⟨fun a => (screen a).getD (g a), Computable.option_getD screen_computable hg,?_⟩
    intro a
    dsimp only
    cases he : screen a with
    | none => exact hc a he
    | some r => exact screen_correct he

end Arena
