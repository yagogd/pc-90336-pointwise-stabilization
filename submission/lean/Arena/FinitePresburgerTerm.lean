import Arena.FinitePresburgerBind

/-! Term calculus for arbitrary integer-valued Presburger functions. -/

namespace Arena.Presburger

variable {α : Type} [Primcodable α] {e f : α → Env → Int}
  {a : α → Int} {d : α → Nat} {P : α → Env → Prop}

theorem Term.const (a : Int) : Term (fun (_ : α) _ => a) := (Expr.const a).term

theorem Term.param (ha : Primrec a) : Term (fun z _ => a z) := (Expr.param ha).term

theorem Term.nat (hd : Primrec d) : Term (fun z _ => (d z : Int)) :=
  Term.param (Finite.cast_pr.comp hd)

theorem Term.var (hd : Primrec d) : Term (fun z ρ => ρ (d z)) := (Expr.var hd).term

theorem Term.atIndex (i : Nat) : Term (fun (_ : α) ρ => ρ i) := (Expr.atIndex i).term

theorem Term.relate (he : Term e) (hf : Term f) (op : Int → Int → Prop)
    (hop : Rel (fun (_ : α) ρ => op (ρ 1) (ρ 0))) :
    Rel (fun z ρ => op (e z ρ) (f z ρ)) :=
  he.bind (R := fun z ρ x => op x (f z ρ))
    (hf.tail.bind (R := fun _ ρ y => op (ρ 0) y) hop)

theorem Term.binary (he : Term e) (hf : Term f) (op : Int → Int → Int)
    (hop : Rel (fun (_ : α) ρ => op (ρ 1) (ρ 0) = ρ 2)) :
    Term (fun z ρ => op (e z ρ) (f z ρ)) :=
  he.tail.bind (R := fun z ρ x => op x (f z (Presburger.tail ρ)) = ρ 0)
    (hf.tail.tail.bind (R := fun _ ρ y => op (ρ 0) y = ρ 1) hop)

theorem Term.unary (he : Term e) (op : α → Int → Int)
    (hop : Rel (fun z ρ => op z (ρ 0) = ρ 1)) :
    Term (fun z ρ => op z (e z ρ)) :=
  he.tail.bind (R := fun z ρ x => op z x = ρ 0) hop

theorem Term.le (he : Term e) (hf : Term f) : Rel (fun z ρ => e z ρ ≤ f z ρ) :=
  he.relate hf (· ≤ ·) ((Expr.atIndex 1).le (Expr.atIndex 0))

theorem Term.lt (he : Term e) (hf : Term f) : Rel (fun z ρ => e z ρ < f z ρ) :=
  he.relate hf (· < ·) ((Expr.atIndex 1).lt (Expr.atIndex 0))

theorem Term.eq (he : Term e) (hf : Term f) : Rel (fun z ρ => e z ρ = f z ρ) :=
  he.relate hf (· = ·) ((Expr.atIndex 1).eq (Expr.atIndex 0))

theorem Term.ne (he : Term e) (hf : Term f) : Rel (fun z ρ => e z ρ ≠ f z ρ) := (he.eq hf).not

theorem Term.add (he : Term e) (hf : Term f) : Term (fun z ρ => e z ρ + f z ρ) :=
  he.binary hf (· + ·) (((Expr.atIndex 1).add (Expr.atIndex 0)).eq (Expr.atIndex 2))

theorem Term.sub (he : Term e) (hf : Term f) : Term (fun z ρ => e z ρ - f z ρ) :=
  he.binary hf (· - ·) (((Expr.atIndex 1).sub (Expr.atIndex 0)).eq (Expr.atIndex 2))

theorem Term.neg (he : Term e) : Term (fun z ρ => -e z ρ) :=
  he.unary (fun _ x => -x) ((Expr.atIndex 0).neg.eq (Expr.atIndex 1))

theorem Term.scale (he : Term e) (ha : Primrec a) : Term (fun z ρ => a z * e z ρ) :=
  he.unary (fun z x => a z*x) (((Expr.atIndex 0).scale ha).eq (Expr.atIndex 1))

theorem Term.scaleRight (he : Term e) (ha : Primrec a) : Term (fun z ρ => e z ρ * a z) :=
  (he.scale ha).congr (fun _ _ => Int.mul_comm ..)

theorem Term.dvd (he : Term e) (ha : Primrec a) : Rel (fun z ρ => a z ∣ e z ρ) :=
  he.bind (R := fun z _ x => a z ∣ x) ((Expr.atIndex 0).dvd ha)

theorem Term.modEq (he : Term e) (hf : Term f) (ha : Primrec a) :
    Rel (fun z ρ => e z ρ % a z = f z ρ % a z) :=
  ((he.sub hf).dvd ha).congr (fun _ _ =>
    Int.dvd_iff_emod_eq_zero.trans Int.emod_eq_emod_iff_emod_sub_eq_zero.symm)

theorem Term.ite [∀ z ρ, Decidable (P z ρ)] (hp : Rel P) (he : Term e) (hf : Term f) :
    Term (fun z ρ => if P z ρ then e z ρ else f z ρ) := by
  refine ((hp.tail.and he.graph).or (hp.tail.not.and hf.graph)).congr ?_
  intro z ρ
  by_cases h : P z (Presburger.tail ρ) <;> simp [h]

theorem Term.max (he : Term e) (hf : Term f) : Term (fun z ρ => max (e z ρ) (f z ρ)) := by
  refine (Term.ite (he.le hf) hf he).congr ?_
  intro z ρ
  split <;> omega

theorem Term.min (he : Term e) (hf : Term f) : Term (fun z ρ => min (e z ρ) (f z ρ)) := by
  refine (Term.ite (he.le hf) he hf).congr ?_
  intro z ρ
  split <;> omega

theorem Term.abs (he : Term e) : Term (fun z ρ => ((e z ρ).natAbs : Int)) :=
  (he.max he.neg).congr (fun _ _ => by omega)

theorem Term.toNat (he : Term e) : Term (fun z ρ => ((e z ρ).toNat : Int)) :=
  (he.max (Term.const 0)).congr (fun _ _ => by omega)

theorem Term.divNat (he : Term e) (hd : Primrec d) :
    Term (fun z ρ => e z ρ / (d z : Int)) := by
  apply he.unary (fun z x => x / (d z : Int))
  have hk := Finite.cast_pr.comp hd
  have yk := (Expr.atIndex 1).scaleRight hk
  refine (Rel.ite (Primrec.eq.comp hd (Primrec.const 0))
    ((Expr.const 0).eq (Expr.atIndex 1))
    ((yk.le (Expr.atIndex 0)).and ((Expr.atIndex 0).lt (yk.add (Expr.param hk))))).congr ?_
  intro z ρ
  by_cases h : d z = 0
  · simp [h]
  · rw [ite_eq_right h]
    exact (Int.ediv_eq_iff_of_pos (show 0 < (d z : Int) by omega)).symm

theorem Term.modNat (he : Term e) (hd : Primrec d) :
    Term (fun z ρ => e z ρ % (d z : Int)) :=
  (he.sub ((he.divNat hd).scale (Finite.cast_pr.comp hd))).congr (fun _ _ => by
    rw [Int.mul_ediv_self]
    omega)

end Arena.Presburger
