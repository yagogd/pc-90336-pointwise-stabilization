import Arena.FiniteTemplate
import Arena.FinitePhaseEffective

/-! Primitive recursion for directed template tests. -/

namespace Arena.Finite

open Slope

variable {α β : Type} [Primcodable α] [Primcodable β]

def TemplatePR (l : α → Template) : Prop :=
  Primrec₂ (fun z => fun e : Site × Site => l z e.1 e.2)

theorem TemplatePR.val {l : α → Template} (hl : TemplatePR l) {g : β → α} {x y : β → Site}
    (hg : Primrec g) (hx : Primrec x) (hy : Primrec y) :
    Primrec (fun z => l (g z) (x z) (y z)) := Primrec₂.comp hl hg (hx.pair hy)

theorem TemplatePR.pull {l : α → Template} (hl : TemplatePR l) {g : β → α} (hg : Primrec g) :
    TemplatePR (fun z => l (g z)) :=
  hl.val (hg.comp Primrec.fst) (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)

def TemplateTest (test : α → Template → Bool) : Prop :=
  ∀ {γ : Type} [Primcodable γ] {s : γ → α} {l : γ → Template},
    Primrec s → TemplatePR l → Primrec (fun z => test (s z) (l z))

theorem edges_pr : Primrec₂ edges := by
  unfold Primrec₂ edges
  apply Primrec.list_flatMap residuesBox_pr
  unfold Primrec₂
  exact Primrec.list_cons.comp (Primrec.snd.pair (east_pr.comp Primrec.snd))
    (Primrec.list_cons.comp (Primrec.snd.pair (west_pr.comp Primrec.snd))
      (Primrec.list_cons.comp (Primrec.snd.pair (north_pr.comp Primrec.snd))
        (Primrec.list_cons.comp (Primrec.snd.pair (south_pr.comp Primrec.snd))
          (Primrec.const []))))

theorem validTest_pr {b : α → Field} {p q : α → Nat} {l : α → Template}
    (hb : Primrec₂ b) (hp : Primrec p) (hq : Primrec q) (hl : TemplatePR l) :
    Primrec (fun z => validTest (b z) (p z) (q z) (l z)) := by
  unfold validTest
  apply Primrec.list_all (residuesBox_pr.comp hp hq)
  unfold Primrec₂
  have v {dir : Site → Site} (hd : Primrec dir) :
      Primrec (fun z : α × Site => l z.1 z.2 (dir z.2)) :=
    hl.val Primrec.fst Primrec.snd (hd.comp Primrec.snd)
  exact (le_pr.comp (cast_pr.comp hb) (add_pr.comp (add_pr.comp (add_pr.comp
    (add_pr.comp (v east_pr) (v west_pr)) (v north_pr)) (v south_pr)) (Primrec.const 3))).decide

theorem signedAny_pr {p q B : α → Nat} {test : α → Signed → Bool}
    (hp : Primrec p) (hq : Primrec q) (hb : Primrec B) (ht : SignedTest test) :
    Primrec (fun z => signedAny (p z) (q z) (B z) (test z)) := by
  unfold signedAny
  apply anyLabel_pr (Primrec.nat_mul.comp (Primrec.const 2) hb) (residuesBox_pr.comp hp hq)
  exact ht Primrec.fst (unbias_pr (hb.comp Primrec.fst) (pull lookup_pr Primrec.snd))

theorem makeTemplate_pr {p q : α → Nat} {e w n s : α → Signed}
    (hp : Primrec p) (hq : Primrec q) (he : Primrec₂ e) (hw : Primrec₂ w)
    (hn : Primrec₂ n) (hs : Primrec₂ s) :
    TemplatePR (fun z => makeTemplate (p z) (q z) (e z) (w z) (n z) (s z)) := by
  have x : Primrec (fun z : α × Site × Site => z.2.1) := Primrec.fst.comp Primrec.snd
  have y : Primrec (fun z : α × Site × Site => z.2.2) := Primrec.snd.comp Primrec.snd
  have r := repOf_pr (hp.comp Primrec.fst) (hq.comp Primrec.fst) x
  exact Primrec.ite (Primrec.eq.comp y (east_pr.comp x)) (he.comp Primrec.fst r)
    (Primrec.ite (Primrec.eq.comp y (west_pr.comp x)) (hw.comp Primrec.fst r)
      (Primrec.ite (Primrec.eq.comp y (north_pr.comp x)) (hn.comp Primrec.fst r)
        (hs.comp Primrec.fst r)))

theorem templateScan_pr {p q B : α → Nat} {test : α → Template → Bool}
    (hp : Primrec p) (hq : Primrec q) (hb : Primrec B) (ht : TemplateTest test) :
    Primrec (fun z => templateScan (p z) (q z) (B z) (test z)) := by
  unfold templateScan
  apply signedAny_pr hp hq hb
  intro γ _ f1 e hf1 he
  apply signedAny_pr (hp.comp hf1) (hq.comp hf1) (hb.comp hf1)
  intro δ _ f2 w hf2 hw
  have h12 := hf1.comp hf2
  apply signedAny_pr (hp.comp h12) (hq.comp h12) (hb.comp h12)
  intro ε _ f3 n hf3 hn
  have h123 := h12.comp hf3
  apply signedAny_pr (hp.comp h123) (hq.comp h123) (hb.comp h123)
  intro ζ _ f4 s hf4 hs
  have h34 := hf3.comp hf4
  have h234 := hf2.comp h34
  have root := hf1.comp h234
  exact ht root (makeTemplate_pr (hp.comp root) (hq.comp root)
    (pullSigned he h234) (pullSigned hw h34) (pullSigned hn hf4) hs)

theorem limit_pr {p q D : α → Nat} (hp : Primrec p) (hq : Primrec q) (hd : Primrec D) :
    Primrec (fun z => Scaled.limit (p z) (q z) (D z)) :=
  Primrec.nat_add.comp (Primrec.const 3) (Primrec.nat_mul.comp (Primrec.const 3)
    (Primrec.nat_add.comp (toll_pr.comp (Primrec.nat_add.comp hp hq) (Primrec.const 0)) hd))

end Arena.Finite
