import Arena.AltRadius
import Arena.FiniteInt

/-! Primitive recursion for the explicit geometric radius. -/
namespace Arena.Alt.Radius

theorem precision_pr : Primrec₂ precision := by
  have H : Primrec₂ (fun L C : Nat => L*C+C) :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp Primrec.fst Primrec.snd) Primrec.snd
  exact Primrec.succ.comp (Primrec.nat_mul.comp
    (Primrec.nat_mul.comp (Primrec.const 2) H)
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst)
      (Primrec.succ.comp H)))

theorem reach_pr : Primrec₂ reach :=
  Primrec.nat_add.comp
    (Primrec.nat_mul.comp
      (Primrec.nat_add.comp
        (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst) Primrec.snd)
        (Primrec.const 2))
      precision_pr)
    Primrec.snd

theorem bound_pr : Primrec₂ bound :=
  Primrec.nat_add.comp reach_pr
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst)
      (Primrec.nat_mul.comp reach_pr precision_pr))

#print axioms bound_pr

end Arena.Alt.Radius
