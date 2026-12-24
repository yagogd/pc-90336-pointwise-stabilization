import Arena.FinitePass
import Arena.FiniteLinearEffective
import Arena.FiniteTemplateEffective

/-! Primitive recursion for joint membership, one-sided perturbation
and the exact two-sided cylinder pass test. -/

namespace Arena.Finite

open Slope

variable {α : Type} [Primcodable α]

theorem times_pr : Primrec₂ times :=
  (mul_pr.comp Primrec.fst (Primrec.fst.comp Primrec.snd)).pair
    (mul_pr.comp Primrec.fst (Primrec.snd.comp Primrec.snd))

theorem normal_pr : Primrec normal := (neg_pr.comp Primrec.snd).pair Primrec.fst

theorem intMax_pr : Primrec₂ (fun x y : Int => max x y) := by
  refine (Primrec.ite (le_pr.comp Primrec.fst Primrec.snd) Primrec.snd Primrec.fst).of_eq ?_
  intro z
  change (if z.1 ≤ z.2 then z.2 else z.1) = max z.1 z.2
  split <;> omega

theorem index_pr : Primrec₂ index :=
  Primrec.nat_add.comp
    (Primrec.nat_add.comp (pos_pr.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.nat_mul.comp Primrec.fst (pos_pr.comp (Primrec.fst.comp Primrec.snd))))
    (Primrec.const 3)

theorem dotForm_pr : Primrec dotForm :=
  Linear.add_pr.comp
    (Linear.scale_pr.comp Primrec.fst (Primrec.const (Linear.var 0)))
    (Linear.scale_pr.comp Primrec.snd (Primrec.const (Linear.var 1)))

theorem levelForm_pr {p q : α → Nat} {x : α → Site} (hp : Primrec p)
    (hq : Primrec q) (hx : Primrec x) :
    Primrec (fun z => levelForm (p z) (q z) (x z)) :=
  Linear.add_pr.comp
    (Linear.var_pr.comp (index_pr.comp hq (repOf_pr hp hq hx)))
    (dotForm_pr.comp (cell_pr hp hq hx))

theorem fitRows_pr {p q : α → Nat} {l : α → Template} (hp : Primrec p)
    (hq : Primrec q) (hl : TemplatePR l) :
    Primrec (fun z => fitRows (p z) (q z) (l z)) := by
  unfold fitRows
  apply Primrec.list_map (edges_pr.comp hp hq)
  exact Linear.le_pr.comp (Linear.const_pr.comp hl)
    (Linear.sub_pr.comp
      (levelForm_pr (hp.comp Primrec.fst) (hq.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
      (levelForm_pr (hp.comp Primrec.fst) (hq.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)))

theorem memberTest_pr {p q : α → Nat} {l : α → Template} {s : α → Linear.System}
    (hp : Primrec p) (hq : Primrec q) (hl : TemplatePR l) (hs : Primrec s) :
    Primrec (fun z => memberTest (p z) (q z) (l z) (s z)) :=
  Linear.solve_pr.comp (Primrec.list_append.comp hs (fitRows_pr hp hq hl))

theorem fixedSpeed_pr : Primrec fixedSpeed :=
  Primrec.list_append.comp
    (Linear.eq_pr.comp (Primrec.const (Linear.var 0)) (Linear.const_pr.comp Primrec.fst))
    (Linear.eq_pr.comp (Primrec.const (Linear.var 1)) (Linear.const_pr.comp Primrec.snd))

theorem joint_pr {k : α → Int} {l m : α → Template}
    (hk : Primrec k) (hl : TemplatePR l) (hm : TemplatePR m) :
    TemplatePR (fun z => joint (k z) (l z) (m z)) :=
  intMax_pr.comp (mul_pr.comp (hk.comp Primrec.fst) hl) (mul_pr.comp (hk.comp Primrec.fst) hm)

theorem commonTest_pr {p q : α → Nat} {v : α → Site} {k : α → Int} {l m : α → Template}
    (hp : Primrec p) (hq : Primrec q) (hv : Primrec v) (hk : Primrec k)
    (hl : TemplatePR l) (hm : TemplatePR m) :
    Primrec (fun z => commonTest (p z) (q z) (v z) (k z) (l z) (m z)) :=
  memberTest_pr hp hq (joint_pr hk hl hm) (fixedSpeed_pr.comp hv)

theorem roomRows_pr {t : α → Site} {n k e : α → Int} (ht : Primrec t)
    (hn : Primrec n) (hk : Primrec k) (he : Primrec e) :
    Primrec (fun z => roomRows (t z) (n z) (k z) (e z)) := by
  have v := normal_pr.comp ht
  have a : Primrec (fun _ : α => Linear.var 2) := Primrec.const _
  have x := Linear.eq_pr.comp (Primrec.const (Linear.var 0))
    (Linear.scale_pr.comp (Primrec.fst.comp v) a)
  have y := Linear.eq_pr.comp (Primrec.const (Linear.var 1))
    (Linear.scale_pr.comp (Primrec.snd.comp v) a)
  have r := Linear.lt_pr.comp (Primrec.const (Linear.const 0))
    (Linear.scale_pr.comp he (Linear.sub_pr.comp (Linear.scale_pr.comp hk a)
      (Linear.const_pr.comp hn)))
  exact Primrec.list_append.comp (Primrec.list_append.comp x y)
    (Primrec.list_cons.comp (Primrec.const (Linear.le (Linear.const 0) (Linear.var 2)))
      (Primrec.list_cons.comp r (Primrec.const [])))

theorem stretchTest_pr {b : α → Field} {p q : α → Nat} {t : α → Site}
    {n k e : α → Int} {l : α → Template} (hb : Primrec₂ b) (hp : Primrec p) (hq : Primrec q)
    (ht : Primrec t) (hn : Primrec n) (hk : Primrec k) (he : Primrec e) (hl : TemplatePR l) :
    Primrec (fun z => stretchTest (b z) (p z) (q z) (t z) (n z) (k z) (e z) (l z)) :=
  Primrec.and.comp (validTest_pr hb hp hq hl) (memberTest_pr hp hq hl (roomRows_pr ht hn hk he))

theorem passTest_pr {b : α → Field} {p q : α → Nat} {t : α → Site} {n k : α → Int}
    (hb : Primrec₂ b) (hp : Primrec p) (hq : Primrec q) (ht : Primrec t)
    (hn : Primrec n) (hk : Primrec k) :
    Primrec (fun z => passTest (b z) (p z) (q z) (t z) (n z) (k z)) := by
  have v := times_pr.comp hn (normal_pr.comp ht)
  have cap := limit_pr hp hq (radius_pr.comp v)
  unfold passTest
  apply templateScan_pr hp hq cap
  intro γ _ f l hf hl
  have pf := hp.comp hf
  have qf := hq.comp hf
  apply Primrec.and.comp
  · exact stretchTest_pr (pull hb hf) pf qf (ht.comp hf) (hn.comp hf)
      (hk.comp hf) (Primrec.const 1) hl
  · apply Primrec.ite (Primrec.eq.comp (hn.comp hf) (Primrec.const 0))
    · exact commonTest_pr pf qf (v.comp hf) (hk.comp hf) hl hl
    · apply templateScan_pr pf qf (cap.comp hf)
      intro δ _ g m hg hm
      have root := hf.comp hg
      exact Primrec.and.comp (stretchTest_pr (pull hb root) (hp.comp root) (hq.comp root)
        (ht.comp root) (hn.comp root) (hk.comp root) (Primrec.const (-1)) hm)
        (commonTest_pr (hp.comp root) (hq.comp root) (v.comp root) (hk.comp root) (hl.pull hg) hm)

end Arena.Finite
