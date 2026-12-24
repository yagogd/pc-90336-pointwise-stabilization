import Arena.AltRadiusEffective
import Arena.TiltRadius
import Arena.Regularization

/-! Primitive recursion for the radius and the gradient bound. -/
namespace Arena.Slope

theorem radial_pr : Primrec₂ radial :=
  Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst) Primrec.snd

theorem span_pr : Primrec₂ span :=
  Primrec.nat_mul.comp (Primrec.const 3) Primrec.nat_add

theorem smallBox_pr : Primrec₂ smallBox :=
  Primrec.nat_add.comp (Primrec.nat_mul.comp radial_pr span_pr) span_pr

theorem budgetRadius_pr : Primrec₂ budgetRadius :=
  Primrec.nat_mul.comp (Primrec.const 2)
    (Primrec.nat_add.comp (Alt.Radius.bound_pr.comp radial_pr span_pr) smallBox_pr)

end Arena.Slope

namespace Arena.Alt

variable {α : Type} [Primcodable α] {p q T r B m : α → Nat}

theorem gapCost_iter (r B m : Nat) :
    (fun x : Nat => 4*x+3+3*B)^[r] m = gapCost r B m := by
  induction r generalizing m with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply,gapCost,ih]

theorem gapCost_pr (hr : Primrec r) (hB : Primrec B) (hm : Primrec m) :
    Primrec (fun z => gapCost (r z) (B z) (m z)) := by
  have step : Primrec₂ (fun z : α => fun x : Nat => 4*x+3+3*(B z)) :=
    Primrec.nat_add.comp
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) Primrec.snd) (Primrec.const 3))
      (Primrec.nat_mul.comp (Primrec.const 3) (hB.comp Primrec.fst))
  exact (Primrec.nat_iterate hr hm step).of_eq (fun z => gapCost_iter _ _ _)

theorem regularGradient_pr (hp : Primrec p) (hq : Primrec q) (hT : Primrec T) :
    Primrec (fun z => regularGradient (p z) (q z) (T z)) := by
  have sum := Primrec.nat_add.comp hp hq
  have floor := Primrec.nat_mul.comp hT (Primrec.nat_add.comp (Primrec.succ.comp sum) sum)
  exact Primrec.nat_add.comp (gapCost_pr sum floor (Primrec.const 0)) floor

end Arena.Alt
