import Arena.FiniteLinearCode
import Arena.FiniteLinearSolve

/-! Primitive recursion for both the decision and the construction of
a common denominator and a finite assignment. -/

namespace Arena.Linear

open Arena.Finite

variable {α : Type} [Primcodable α]

theorem margin_pr {a b : α → Int} {z : α → Slot} (ha : Primrec a) (hb : Primrec b)
    (hz : Primrec z) : Primrec (fun x => margin (a x) (b x) (z x)) :=
  Finite.add_pr.comp (mul_pr.comp ha (Primrec.fst.comp hz))
    (mul_pr.comp (Primrec.snd.comp hz) hb)

theorem cut_pr {p : α → Bool} {a b M : α → Int} (hp : Primrec p)
    (ha : Primrec a) (hb : Primrec b) (hm : Primrec M) :
    Primrec (fun x => cut (p x) (a x) (b x) (M x)) :=
  (Finite.add_pr.comp (mul_pr.comp (neg_pr.comp hb) hm)
    (Primrec.ite (Primrec.eq.comp hp (Primrec.const true))
      (Primrec.const 1) (Primrec.const 0))).pair (mul_pr.comp ha hm)

theorem rest_pr {i : α → Nat} {w : α → Witness} {r : α → Ineq}
    (hi : Primrec i) (hw : Primrec w) (hr : Primrec r) :
    Primrec (fun z => rest (i z) (w z) (r z)) :=
  valWitness_pr (Primrec.snd.comp (drop_pr.comp hi hr)) hw

theorem fine_pr {i : α → Nat} {w : α → Witness} {s : α → System}
    (hi : Primrec i) (hw : Primrec w) (hs : Primrec s) :
    Primrec (fun z => fine (i z) (w z) (s z)) := by
  let step := fun (z : α) (a : Ineq × Int) =>
    ((coef (i z) a.1).natAbs : Int) + (rest (i z) (w z) a.1).natAbs + a.2
  have ht : Primrec₂ step := Finite.add_pr.comp
    (Finite.add_pr.comp
      (cast_pr.comp (abs_pr.comp (coef_pr.comp (hi.comp Primrec.fst)
        (Primrec.fst.comp Primrec.snd))))
      (cast_pr.comp (abs_pr.comp (rest_pr (hi.comp Primrec.fst)
        (hw.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)))))
    (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr hs (Primrec.const 1) ht

theorem passes_pr : Primrec₂ passes :=
  Primrec.and.comp (Finite.le_pr.comp (Primrec.const 0) Primrec.snd).decide
    (Primrec.or.comp (Primrec.not.comp Primrec.fst)
      (Finite.lt_pr.comp (Primrec.const 0) Primrec.snd).decide)

theorem adjust_pr {i : α → Nat} {w : α → Witness} {M : α → Int}
    {r : α → Ineq} {z : α → Slot} (hi : Primrec i) (hw : Primrec w)
    (hm : Primrec M) (hr : Primrec r) (hz : Primrec z) :
    Primrec (fun x => adjust (i x) (w x) (M x) (r x) (z x)) := by
  have ha := coef_pr.comp hi hr
  have hb := rest_pr hi hw hr
  have hp := Primrec.fst.comp hr
  exact Primrec.cond (passes_pr.comp hp (margin_pr ha hb hz)) hz (cut_pr hp ha hb hm)

theorem choose_pr {i : α → Nat} {w : α → Witness} {M : α → Int} {ls : α → System}
    (hi : Primrec i) (hw : Primrec w) (hm : Primrec M) (hl : Primrec ls) :
    Primrec (fun z => choose (i z) (w z) (M z) (ls z)) := by
  have step : Primrec₂ (fun z (a : Ineq × Slot) => adjust (i z) (w z) (M z) a.1 a.2) :=
    adjust_pr (hi.comp Primrec.fst) (hw.comp Primrec.fst) (hm.comp Primrec.fst)
      (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr hl ((neg_pr.comp hm).pair (Primrec.const 1)) step

theorem slot_pr {i : α → Nat} {s : α → System} {w : α → Witness}
    (hi : Primrec i) (hs : Primrec s) (hw : Primrec w) :
    Primrec (fun z => slot (i z) (s z) (w z)) :=
  choose_pr hi hw (fine_pr hi hw hs) (lowers_pr.comp hi hs)

theorem extend_pr {i : α → Nat} {w : α → Witness} {z : α → Slot}
    (hi : Primrec i) (hw : Primrec w) (hz : Primrec z) :
    Primrec (fun x => extend (i x) (w x) (z x)) :=
  (mul_pr.comp (Primrec.snd.comp hz) (Primrec.fst.comp hw)).pair
    (Primrec.list_cons.comp (hi.pair (Primrec.fst.comp hz))
      (scaleTerms_pr.comp (Primrec.snd.comp hz) (Primrec.snd.comp hw)))

theorem recover_pr {i : α → Nat} {s : α → System} {w : α → Witness}
    (hi : Primrec i) (hs : Primrec s) (hw : Primrec w) :
    Primrec (fun z => recover (i z) (s z) (w z)) :=
  extend_pr hi hw (slot_pr hi hs hw)

theorem unique_pr : Primrec unique := by
  let step := fun (_ : List Nat) (r : Nat × List Nat) =>
    bif r.2.any (fun j => decide (j = r.1)) then r.2 else r.1::r.2
  have h : Primrec₂ step := by
    unfold Primrec₂ step
    apply Primrec.cond
    · apply Primrec.list_any (Primrec.snd.comp Primrec.snd)
      exact (Primrec.eq.comp Primrec.snd
        (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))).decide
    · exact Primrec.snd.comp Primrec.snd
    · exact Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr Primrec.id (Primrec.const []) h

theorem vars_pr : Primrec vars := by
  unfold vars
  apply unique_pr.comp
  apply Primrec.list_flatMap Primrec.id
  unfold Primrec₂
  apply Primrec.list_map (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  exact Primrec.fst.comp Primrec.snd

theorem advance_pr : Primrec₂ advance :=
  (eliminate_pr.comp Primrec.snd (Primrec.fst.comp Primrec.fst)).pair
    (Primrec.list_cons.comp (Primrec.snd.pair (Primrec.fst.comp Primrec.fst))
      (Primrec.snd.comp Primrec.fst))

theorem prepare_pr : Primrec₂ prepare := by
  have step : Primrec₂ (fun (_ : List Nat × System) (a : Stage × Nat) => advance a.1 a.2) :=
    advance_pr.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldl Primrec.fst (Primrec.snd.pair (Primrec.const [])) step

theorem project_pr : Primrec₂ project := Primrec.fst.comp₂ prepare_pr

theorem backward_pr : Primrec₂ backward :=
  recover_pr (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd) Primrec.fst

theorem rebuild_pr {xs : α → List Nat} {s : α → System} {w : α → Witness}
    (hx : Primrec xs) (hs : Primrec s) (hw : Primrec w) :
    Primrec (fun z => rebuild (xs z) (s z) (w z)) := by
  have step : Primrec₂ (fun (_ : α) (a : Witness × Frame) => backward a.1 a.2) :=
    backward_pr.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldl (Primrec.snd.comp (prepare_pr.comp hx hs)) hw step

theorem build_pr : Primrec build :=
  rebuild_pr vars_pr Primrec.id (Primrec.const (1,[]))

theorem check_pr : Primrec₂ check := by
  unfold Primrec₂ check
  apply Primrec.and.comp
  · exact (Finite.lt_pr.comp (Primrec.const 0) (Primrec.fst.comp Primrec.snd)).decide
  · apply Primrec.list_all Primrec.fst
    exact passes_pr.comp (Primrec.fst.comp Primrec.snd)
      (valWitness_pr (Primrec.snd.comp Primrec.snd) (Primrec.snd.comp Primrec.fst))

theorem solve_pr : Primrec solve := check_pr.comp Primrec.id build_pr
theorem solve_computable : Computable solve := solve_pr.to_comp

end Arena.Linear
