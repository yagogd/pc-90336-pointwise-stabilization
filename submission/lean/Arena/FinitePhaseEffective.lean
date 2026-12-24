import Arena.FinitePhase
import Arena.FiniteScreen

/-! Effective affine profiles and exact residual representatives. -/

namespace Arena.Finite

open Slope

variable {α β : Type} [Primcodable α] [Primcodable β]

theorem quotient_pr : Primrec₂ (fun x : Int => fun p : Nat => x / p) := by
  unfold Primrec₂
  have aux : Primrec (fun z : Int × Nat =>
      ((z.1.toNat + (-z.1).toNat * z.2.pred) / z.2 : Nat)) :=
    Primrec.nat_div.comp (Primrec.nat_add.comp (pos_pr.comp Primrec.fst)
      (Primrec.nat_mul.comp (negPart_pr.comp Primrec.fst)
        (Primrec.pred.comp Primrec.snd))) Primrec.snd
  refine (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0)) (Primrec.const (0:Int))
    (diff_pr.comp aux (negPart_pr.comp Primrec.fst))).of_eq ?_
  rintro ⟨x,(_|p)⟩
  · simp
  · have eq : ((x.toNat + (-x).toNat * p : Nat) : Int) =
        x + ((-x).toNat : Int) * ((p+1 : Nat) : Int) := by
      simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_one, Int.mul_add, Int.mul_one]
      omega
    have e := congrArg (fun z : Int => z / ((p+1 : Nat) : Int)) eq
    rw [Int.add_mul_ediv_right _ _ (by omega),← Int.natCast_ediv] at e
    simp only [Nat.succ_ne_zero,ite_false,Nat.pred_succ]
    omega

theorem pullSigned {u : α → Signed} (hu : Primrec₂ u) {f : β → α} (hf : Primrec f) :
    Primrec₂ (fun z => u (f z)) :=
  hu.comp₂ (hf.comp₂ Primrec₂.left) Primrec₂.right

theorem weakenSigned {u : α → Signed} (hu : Primrec₂ u) :
    Primrec₂ (fun z : α × β => u z.1) :=
  pullSigned hu Primrec.fst

theorem cell_pr {p q : α → Nat} (hp : Primrec p) (hq : Primrec q) {x : α → Site}
    (hx : Primrec x) : Primrec (fun z => cell (p z) (q z) (x z)) :=
  (quotient_pr.comp (Primrec.fst.comp hx) hp).pair
    (quotient_pr.comp (Primrec.snd.comp hx) hq)

theorem dot_pr : Primrec₂ dot := projection_pr

theorem profileBound_pr {p q : α → Nat} {v : α → Site}
    (hp : Primrec p) (hq : Primrec q) (hv : Primrec v) :
    Primrec (fun z => profileBound (p z) (q z) (v z)) :=
  Primrec.nat_add.comp (toll_pr.comp (Primrec.nat_add.comp hp hq) (Primrec.const 0))
    (radius_pr.comp hv)

theorem bias_pr {M : α → Nat} {f : α → Signed} (hM : Primrec M) (hf : Primrec₂ f) :
    Primrec₂ (fun z => bias (M z) (f z)) :=
  pos_pr.comp (add_pr.comp hf (cast_pr.comp (hM.comp Primrec.fst)))

theorem unbias_pr {M : α → Nat} {a : α → Field} (hM : Primrec M) (ha : Primrec₂ a) :
    Primrec₂ (fun z => unbias (M z) (a z)) :=
  diff_pr.comp ha (hM.comp Primrec.fst)

theorem phase_pr {p q : α → Nat} {v : α → Site} {u : α → Signed}
    (hp : Primrec p) (hq : Primrec q) (hv : Primrec v) (hu : Primrec₂ u) :
    Primrec₂ (fun z => phase (p z) (q z) (v z) (u z)) :=
  add_pr.comp (hu.comp Primrec.fst (repOf_pr (hp.comp Primrec.fst) (hq.comp Primrec.fst) Primrec.snd))
    (dot_pr.comp (hv.comp Primrec.fst)
      (cell_pr (hp.comp Primrec.fst) (hq.comp Primrec.fst) Primrec.snd))

theorem fromLabels_pr {p q : α → Nat} {v : α → Site} {a : α → Field}
    (hp : Primrec p) (hq : Primrec q) (hv : Primrec v) (ha : Primrec₂ a) :
    Primrec₂ (fun z => fromLabels (p z) (q z) (v z) (a z)) :=
  phase_pr hp hq hv (unbias_pr (profileBound_pr hp hq hv) ha)

theorem res_pr {b : α → Field} {f : α → Signed} (hb : Primrec₂ b) (hf : Primrec₂ f) :
    Primrec₂ (fun z => res (b z) (f z)) :=
  sub_pr.comp (add_pr.comp (cast_pr.comp hb) (mul_pr.comp (Primrec.const 4) hf))
    (add_pr.comp (add_pr.comp (add_pr.comp (hf.comp Primrec.fst (east_pr.comp Primrec.snd))
      (hf.comp Primrec.fst (west_pr.comp Primrec.snd)))
      (hf.comp Primrec.fst (north_pr.comp Primrec.snd)))
      (hf.comp Primrec.fst (south_pr.comp Primrec.snd)))

theorem asField_pr {b : α → Field} {f : α → Signed} (hb : Primrec₂ b) (hf : Primrec₂ f) :
    Primrec₂ (fun z => asField (b z) (f z)) :=
  pos_pr.comp₂ (res_pr hb hf)

theorem phaseCheck_pr {b : α → Field} {p q : α → Nat} {f : α → Signed}
    (hb : Primrec₂ b) (hp : Primrec p) (hq : Primrec q) (hf : Primrec₂ f) :
    Primrec (fun z => phaseCheck (b z) (p z) (q z) (f z)) :=
  Primrec.and.comp (Primrec.eq.comp (hf.comp Primrec.id (Primrec.const O)) (Primrec.const 0)).decide
    (Primrec.list_all (residuesBox_pr.comp hp hq)
      (le_pr.comp₂ (res_pr hb hf) (Primrec₂.const 3)).decide)

theorem exactCheck_pr {b : α → Field} {p q : α → Nat} {f : α → Signed}
    (hb : Primrec₂ b) (hp : Primrec p) (hq : Primrec q) (hf : Primrec₂ f) :
    Primrec (fun z => exactCheck (b z) (p z) (q z) (f z)) :=
  Primrec.list_all (residuesBox_pr.comp hp hq)
    (le_pr.comp₂ (Primrec₂.const 0) (res_pr hb hf)).decide

/-- The parameter map allows nested and shared scans. -/
def SignedTest (test : α → Signed → Bool) : Prop :=
  ∀ {γ : Type} [Primcodable γ] {s : γ → α} {f : γ → Signed},
    Primrec s → Primrec₂ f → Primrec (fun z => test (s z) (f z))

def FieldTest (test : α → Field → Bool) : Prop :=
  ∀ {γ : Type} [Primcodable γ] {s : γ → α} {u : γ → Field},
    Primrec s → Primrec₂ u → Primrec (fun z => test (s z) (u z))

theorem phaseScan_pr {b : α → Field} {p q : α → Nat} {v : α → Site}
    {test : α → Signed → Bool} (hb : Primrec₂ b) (hp : Primrec p) (hq : Primrec q)
    (hv : Primrec v) (ht : SignedTest test) :
    Primrec (fun z => phaseScan (b z) (p z) (q z) (v z) (test z)) := by
  have bd := profileBound_pr hp hq hv
  have hf : Primrec₂ (fun z : α × Table =>
      fromLabels (p z.1) (q z.1) (v z.1) (lookup z.2)) :=
    fromLabels_pr (hp.comp Primrec.fst) (hq.comp Primrec.fst) (hv.comp Primrec.fst)
      (pull lookup_pr Primrec.snd)
  unfold phaseScan
  apply anyLabel_pr (Primrec.nat_mul.comp (Primrec.const 2) bd) (residuesBox_pr.comp hp hq)
  exact Primrec.and.comp (phaseCheck_pr (weaken hb) (hp.comp Primrec.fst)
    (hq.comp Primrec.fst) hf) (ht Primrec.fst hf)

theorem goodTest_pr {b : α → Field} {p q : α → Nat} {v : α → Site}
    (hb : Primrec₂ b) (hp : Primrec p) (hq : Primrec q) (hv : Primrec v) :
    Primrec (fun z => goodTest (b z) (p z) (q z) (v z)) := by
  refine phaseScan_pr (test := fun _ _ => true) hb hp hq hv ?_
  intro γ _ s f _ _
  exact Primrec.const true

theorem representativeScan_pr {b : α → Field} {p q : α → Nat} {v : α → Site}
    {test : α → Field → Bool} (hb : Primrec₂ b) (hp : Primrec p) (hq : Primrec q)
    (hv : Primrec v) (ht : FieldTest test) :
    Primrec (fun z => representativeScan (b z) (p z) (q z) (v z) (test z)) := by
  refine phaseScan_pr (test := fun z f =>
    exactCheck (b z) (p z) (q z) f && test z (asField (b z) f)) hb hp hq hv ?_
  intro γ _ s f hs hf
  exact Primrec.and.comp (exactCheck_pr (pull hb hs) (hp.comp hs) (hq.comp hs) hf)
    (ht hs (asField_pr (pull hb hs) hf))

end Arena.Finite
