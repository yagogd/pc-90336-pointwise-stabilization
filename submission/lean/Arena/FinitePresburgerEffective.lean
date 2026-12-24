import Arena.FinitePresburgerElim
import Arena.FiniteLinearCode

/-! Primitive recursion for every operation in the elimination algorithm.
The size of the projected formula may grow rapidly. Termination and
uniform computability require no size bound supplied by an oracle. -/

namespace Arena.Presburger

open Arena.Finite

variable {α : Type} [Primcodable α] {i : α → Nat} {s : α → Formula}
  {l : α → Lit} {c : α → Clause} {w : α → Candidate} {ρ : α → Env}

theorem lit_pr : Primrec lit :=
  Primrec.list_cons.comp (Primrec.list_cons.comp Primrec.id (Primrec.const [])) (Primrec.const [])

theorem both_pr : Primrec₂ both := by
  unfold Primrec₂ both
  apply Primrec.list_flatMap Primrec.fst
  apply Primrec.list_map (Primrec.snd.comp Primrec.fst)
  exact Primrec.list_append.comp (Primrec.snd.comp Primrec.fst) Primrec.snd

theorem flip_pr : Primrec flip :=
  Primrec.fst.pair ((Primrec.not.comp (Primrec.fst.comp Primrec.snd)).pair
    (Primrec.snd.comp Primrec.snd))

theorem failClause_pr : Primrec failClause :=
  Primrec.list_map Primrec.id (Primrec.list_cons.comp (flip_pr.comp Primrec.snd) (Primrec.const []))

theorem opposite_pr : Primrec opposite := by
  let step := fun (_ : Formula) (p : Clause × Formula) => both (failClause p.1) p.2
  have hs : Primrec₂ step := both_pr.comp
    (failClause_pr.comp (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr Primrec.id (Primrec.const truth) hs

theorem coeff_pr : Primrec₂ coeff :=
  Linear.coef_pr.comp Primrec.fst (Primrec.snd.comp Primrec.snd)

theorem rest_pr : Primrec₂ rest :=
  Primrec.snd.comp (Linear.drop_pr.comp Primrec.fst (Primrec.snd.comp Primrec.snd))

theorem replace_pr (hi : Primrec i) (hw : Primrec w) (hl : Primrec l) :
    Primrec (fun z => replace (i z) (w z) (l z)) :=
  (Primrec.nat_mul.comp (Primrec.fst.comp hw) (Primrec.fst.comp hl)).pair
    ((Primrec.fst.comp (Primrec.snd.comp hl)).pair
      (Linear.add_pr.comp (Linear.scale_pr.comp (coeff_pr.comp hi hl) (Primrec.snd.comp hw))
        (Linear.scale_pr.comp (cast_pr.comp (Primrec.fst.comp hw)) (rest_pr.comp hi hl))))

theorem attempt_pr (hi : Primrec i) (hc : Primrec c) (hw : Primrec w) :
    Primrec (fun z => attempt (i z) (c z) (w z)) := by
  unfold attempt
  apply Primrec.list_cons.comp ((Primrec.fst.comp hw).pair
    ((Primrec.const true).pair (Primrec.snd.comp hw)))
  apply Primrec.list_map hc
  exact replace_pr (hi.comp Primrec.fst) (hw.comp Primrec.fst) Primrec.snd

theorem stride_pr : Primrec stride := by
  let step := fun (_ : Clause) (p : Lit × Nat) => if p.1.1 = 0 then p.2 else p.1.1*p.2
  have hs : Primrec₂ step := by
    have modulus : Primrec (fun p : Clause × Lit × Nat => p.2.1.1) :=
      Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
    exact Primrec.ite (Primrec.eq.comp modulus (Primrec.const 0)) (Primrec.snd.comp Primrec.snd)
      (Primrec.nat_mul.comp modulus (Primrec.snd.comp Primrec.snd))
  exact Primrec.list_foldr Primrec.id (Primrec.const 1) hs

theorem window_pr : Primrec window := by
  unfold window
  apply Primrec.list_map (Primrec.list_range.comp
    (Primrec.succ.comp (Primrec.nat_add.comp Primrec.id Primrec.id)))
  exact diff_pr.comp Primrec.snd Primrec.fst

theorem boundary_pr {x : α → Int} (hi : Primrec i) (hl : Primrec l) (hx : Primrec x) :
    Primrec (fun z => boundary (i z) (l z) (x z)) := by
  have a := coeff_pr.comp hi hl
  have b := rest_pr.comp hi hl
  have z := Linear.const_pr.comp hx
  exact (abs_pr.comp a).pair (Primrec.ite (lt_pr.comp a (Primrec.const 0))
    (Linear.sub_pr.comp b z) (Linear.sub_pr.comp z b))

theorem candidates_pr : Primrec₂ candidates := by
  have u : Primrec (fun z : Nat × Clause => stride z.2) := stride_pr.comp Primrec.snd
  have keep : Primrec₂ (fun z : Nat × Clause => fun l : Lit =>
      decide (l.1 = 0 ∧ coeff z.1 l ≠ 0)) :=
    ((Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 0)).and
      (Primrec.eq.comp (coeff_pr.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
        (Primrec.const 0)).not).decide
  unfold Primrec₂ candidates
  apply Primrec.list_append.comp
  · apply Primrec.list_map (window_pr.comp u)
    exact (Primrec.const 1).pair (Linear.const_pr.comp Primrec.snd)
  · apply Primrec.list_flatMap (list_filter_pr Primrec.snd keep)
    apply Primrec.list_map (window_pr.comp (Primrec.nat_mul.comp
      (abs_pr.comp (coeff_pr.comp (Primrec.fst.comp Primrec.fst) Primrec.snd))
      (u.comp Primrec.fst)))
    exact boundary_pr (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.snd.comp Primrec.fst) Primrec.snd

theorem projectClause_pr : Primrec₂ projectClause := by
  unfold Primrec₂ projectClause
  apply Primrec.list_map candidates_pr
  exact attempt_pr (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst) Primrec.snd

theorem project_pr : Primrec₂ project := by
  unfold Primrec₂ project
  apply Primrec.list_flatMap Primrec.snd
  exact projectClause_pr.comp (Primrec.fst.comp Primrec.fst) Primrec.snd

theorem projectMany_pr : Primrec₂ projectMany := by
  have hs : Primrec₂ (fun (_ : List Nat × Formula) (z : Nat × Formula) => project z.1 z.2) :=
    project_pr.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr Primrec.fst Primrec.snd hs

theorem variables_pr : Primrec Presburger.variables := by
  unfold Presburger.variables
  apply Primrec.list_flatMap Primrec.id
  apply Primrec.list_flatMap Primrec.snd
  apply Primrec.list_map (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  exact Primrec.fst.comp Primrec.snd

theorem testAtom_pr : Primrec₂ testAtom :=
  Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 0))
    (le_pr.comp (Primrec.const 0) Primrec.snd).decide
    (Primrec.eq.comp (residue_pr.comp Primrec.snd Primrec.fst) (Primrec.const 0)).decide

theorem value_pr {f : α → Form} (hf : Primrec f) (hr : Primrec₂ ρ) :
    Primrec (fun z => value (f z) (ρ z)) := Linear.val_pr hf (Primrec.const 1) hr

theorem testLit_pr (hl : Primrec l) (hr : Primrec₂ ρ) :
    Primrec (fun z => testLit (l z) (ρ z)) :=
  (Primrec.eq.comp (Primrec.fst.comp (Primrec.snd.comp hl))
    (testAtom_pr.comp (Primrec.fst.comp hl)
      (value_pr (Primrec.snd.comp (Primrec.snd.comp hl)) hr))).decide

theorem test_pr (hs : Primrec s) (hr : Primrec₂ ρ) :
    Primrec (fun z => test (s z) (ρ z)) := by
  have h : Primrec₂ (fun z : (α × Clause) × Lit => ρ z.1.1) :=
    hr.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd
  unfold test
  apply Primrec.list_any hs
  apply Primrec.list_all Primrec.snd
  exact testLit_pr Primrec.snd h

theorem evaluate_pr : Primrec evaluate := test_pr Primrec.id (Primrec₂.const 0)
theorem feasible_pr : Primrec feasible :=
  evaluate_pr.comp (projectMany_pr.comp variables_pr Primrec.id)

#print axioms feasible_pr
#print axioms feasible_iff

end Arena.Presburger
