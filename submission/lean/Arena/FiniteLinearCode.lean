import Arena.FiniteLinearElim
import Arena.FiniteInt

/-! Primitive-recursive sparse forms and elimination of a single variable. -/

namespace Arena.Finite

variable {α β : Type} [Primcodable α] [Primcodable β]

theorem list_filter_pr {xs : α → List β} {test : α → β → Bool}
    (hx : Primrec xs) (ht : Primrec₂ test) : Primrec (fun z => (xs z).filter (test z)) := by
  let step := fun (z : α) (a : β × List β) => bif test z a.1 then a.1 :: a.2 else a.2
  have hs : Primrec₂ step :=
    Primrec.cond (ht.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)
  refine (Primrec.list_foldr hx (Primrec.const []) hs).of_eq ?_
  intro z
  induction xs z with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.foldr_cons,List.filter_cons,step,ih]
    cases test z a <;> rfl

end Arena.Finite

namespace Arena.Linear

open Arena.Finite

variable {α : Type} [Primcodable α]

theorem const_pr : Primrec const := Primrec.id.pair (Primrec.const [])
theorem var_pr : Primrec var :=
  (Primrec.const 0).pair
    (Primrec.list_cons.comp (Primrec.id.pair (Primrec.const 1)) (Primrec.const []))

theorem add_pr : Primrec₂ add :=
  (Finite.add_pr.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)).pair
    (Primrec.list_append.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))

theorem scaleTerms_pr : Primrec₂ scaleTerms := by
  unfold Primrec₂ scaleTerms
  apply Primrec.list_map Primrec.snd
  exact (Primrec.fst.comp Primrec.snd).pair (mul_pr.comp
    (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))

theorem scale_pr : Primrec₂ scale :=
  (mul_pr.comp Primrec.fst (Primrec.fst.comp Primrec.snd)).pair
    (scaleTerms_pr.comp Primrec.fst (Primrec.snd.comp Primrec.snd))

theorem sub_pr : Primrec₂ sub :=
  add_pr.comp Primrec.fst (scale_pr.comp (Primrec.const (-1)) Primrec.snd)

theorem le_pr : Primrec₂ le :=
  (Primrec.const false).pair (sub_pr.comp Primrec.snd Primrec.fst)

theorem lt_pr : Primrec₂ lt :=
  (Primrec.const true).pair (sub_pr.comp Primrec.snd Primrec.fst)

theorem eq_pr : Primrec₂ eq :=
  Primrec.list_cons.comp le_pr
    (Primrec.list_cons.comp (le_pr.comp Primrec.snd Primrec.fst) (Primrec.const []))

theorem read_pr : Primrec₂ read := by
  let step := fun (z : Terms × Nat) (a : (Nat × Int) × Int) =>
    if z.2 = a.1.1 then a.1.2 else a.2
  have hs : Primrec₂ step :=
    Primrec.ite (Primrec.eq.comp (Primrec.snd.comp Primrec.fst)
      (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))
      (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr Primrec.fst (Primrec.const 0) hs

theorem sumTerms_pr {xs : α → Terms} {u : α → Nat → Int}
    (hx : Primrec xs) (hu : Primrec₂ u) :
    Primrec (fun z => sumTerms (xs z) (u z)) := by
  let step := fun (z : α) (a : (Nat × Int) × Int) => a.1.2 * u z a.1.1 + a.2
  have hs : Primrec₂ step :=
    Finite.add_pr.comp (mul_pr.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
      (hu.comp Primrec.fst (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))))
      (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr hx (Primrec.const 0) hs

theorem val_pr {f : α → Form} {k : α → Int} {u : α → Nat → Int}
    (hf : Primrec f) (hk : Primrec k) (hu : Primrec₂ u) :
    Primrec (fun z => val (f z) (k z) (u z)) :=
  Finite.add_pr.comp (mul_pr.comp (Primrec.fst.comp hf) hk)
    (sumTerms_pr (Primrec.snd.comp hf) hu)

theorem valWitness_pr {f : α → Form} {w : α → Witness} (hf : Primrec f) (hw : Primrec w) :
    Primrec (fun z => val (f z) (w z).1 (read (w z).2)) := by
  have hu : Primrec₂ (fun z => read (w z).2) :=
    read_pr.comp (Primrec.snd.comp (hw.comp Primrec.fst)) Primrec.snd
  exact val_pr hf (Primrec.fst.comp hw) hu

theorem coef_pr : Primrec₂ coef := by
  have hu : Primrec₂ (fun z : Nat × Ineq => fun j : Nat => if j = z.1 then (1:Int) else 0) :=
    Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.fst.comp Primrec.fst))
      (Primrec.const 1) (Primrec.const 0)
  exact sumTerms_pr (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)) hu

theorem drop_pr : Primrec₂ drop := by
  have keep : Primrec₂ (fun z : Nat × Ineq => fun t : Nat × Int => decide (t.1 ≠ z.1)) :=
    (Primrec.eq.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.fst.comp Primrec.fst)).not.decide
  exact (Primrec.fst.comp Primrec.snd).pair
    ((Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).pair
      (list_filter_pr (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)) keep))

theorem pair_pr {i : α → Nat} {p n : α → Ineq} (hi : Primrec i) (hp : Primrec p)
    (hn : Primrec n) : Primrec (fun z => pair (i z) (p z) (n z)) :=
  (Primrec.or.comp (Primrec.fst.comp hp) (Primrec.fst.comp hn)).pair
    (sub_pr.comp (scale_pr.comp (coef_pr.comp hi hp)
      (Primrec.snd.comp (drop_pr.comp hi hn))) (scale_pr.comp
        (coef_pr.comp hi hn) (Primrec.snd.comp (drop_pr.comp hi hp))))

theorem lowers_pr : Primrec₂ lowers := by
  unfold Primrec₂ lowers
  apply list_filter_pr Primrec.snd
  exact (Finite.lt_pr.comp (Primrec.const 0)
    (coef_pr.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)).decide

theorem uppers_pr : Primrec₂ uppers := by
  unfold Primrec₂ uppers
  apply list_filter_pr Primrec.snd
  exact (Finite.lt_pr.comp (coef_pr.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
    (Primrec.const 0)).decide

theorem independent_pr : Primrec₂ independent := by
  unfold Primrec₂ independent
  apply list_filter_pr Primrec.snd
  exact (Primrec.eq.comp (coef_pr.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
    (Primrec.const 0)).decide

theorem eliminate_pr : Primrec₂ eliminate := by
  unfold Primrec₂ eliminate
  apply Primrec.list_append.comp
  · apply Primrec.list_map independent_pr
    exact drop_pr.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  · apply Primrec.list_flatMap lowers_pr
    unfold Primrec₂
    apply Primrec.list_map (uppers_pr.comp (Primrec.fst.comp Primrec.fst)
      (Primrec.snd.comp Primrec.fst))
    exact pair_pr (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.snd.comp Primrec.fst) Primrec.snd

end Arena.Linear
