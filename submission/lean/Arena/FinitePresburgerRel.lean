import Arena.FinitePresburgerEffective

/-! Working directly with propositions over a free integer environment.
The first argument is arbitrary encoded input, including dimensions,
coefficients and periods. A proof of Rel exhibits a primitive-recursive
compiler for that whole family. Only the environment is symbolic. -/

namespace Arena.Presburger

variable {α β : Type} [Primcodable α] [Primcodable β]

def Expr (e : α → Env → Int) : Prop :=
  ∃ f : α → Form, Primrec f ∧ ∀ z ρ, value (f z) ρ = e z ρ

def Rel (P : α → Env → Prop) : Prop :=
  ∃ s : α → Formula, Primrec s ∧ ∀ z ρ, Sat (s z) ρ ↔ P z ρ

variable {P Q : α → Env → Prop} {e f : α → Env → Int} {r : α → Prop}
  {a : α → Int} {i m : α → Nat} {is : α → List Nat} {g : β → α}

theorem Expr.congr (he : Expr e) (h : ∀ z ρ, e z ρ = f z ρ) : Expr f := by
  obtain ⟨u,hu,eq⟩ := he
  exact ⟨u,hu,fun z ρ => (eq z ρ).trans (h z ρ)⟩

theorem Rel.congr (hp : Rel P) (h : ∀ z ρ, P z ρ ↔ Q z ρ) : Rel Q := by
  obtain ⟨s,hs,eq⟩ := hp
  exact ⟨s,hs,fun z ρ => (eq z ρ).trans (h z ρ)⟩

theorem Expr.comp (he : Expr e) (hg : Primrec g) : Expr (fun z ρ => e (g z) ρ) := by
  obtain ⟨u,hu,eq⟩ := he
  exact ⟨_,hu.comp hg,fun z => eq (g z)⟩

theorem Rel.comp (hp : Rel P) (hg : Primrec g) : Rel (fun z ρ => P (g z) ρ) := by
  obtain ⟨s,hs,eq⟩ := hp
  exact ⟨_,hs.comp hg,fun z => eq (g z)⟩

theorem Expr.param (ha : Primrec a) : Expr (fun z _ => a z) :=
  ⟨_,Linear.const_pr.comp ha,fun _ _ => value_const⟩

theorem Expr.const (a : Int) : Expr (fun (_ : α) _ => a) := Expr.param (Primrec.const a)

theorem Expr.var (hi : Primrec i) : Expr (fun z ρ => ρ (i z)) :=
  ⟨_,Linear.var_pr.comp hi,fun _ _ => value_var⟩

theorem Expr.atIndex (i : Nat) : Expr (fun (_ : α) ρ => ρ i) := Expr.var (Primrec.const i)

theorem Expr.add (he : Expr e) (hf : Expr f) : Expr (fun z ρ => e z ρ + f z ρ) := by
  obtain ⟨u,hu,eu⟩ := he
  obtain ⟨v,hv,ev⟩ := hf
  exact ⟨_,Linear.add_pr.comp hu hv,fun z ρ => by rw [value_add,eu,ev]⟩

theorem Expr.sub (he : Expr e) (hf : Expr f) : Expr (fun z ρ => e z ρ - f z ρ) := by
  obtain ⟨u,hu,eu⟩ := he
  obtain ⟨v,hv,ev⟩ := hf
  exact ⟨_,Linear.sub_pr.comp hu hv,fun z ρ => by rw [value_sub,eu,ev]⟩

theorem Expr.scale (he : Expr e) (ha : Primrec a) : Expr (fun z ρ => a z * e z ρ) := by
  obtain ⟨u,hu,eu⟩ := he
  exact ⟨_,Linear.scale_pr.comp ha hu,fun z ρ => by rw [value_scale,eu]⟩

theorem Expr.scaleRight (he : Expr e) (ha : Primrec a) : Expr (fun z ρ => e z ρ * a z) :=
  (he.scale ha).congr (fun _ _ => Int.mul_comm ..)

theorem Expr.neg (he : Expr e) : Expr (fun z ρ => -e z ρ) :=
  (he.scale (Primrec.const (-1))).congr (fun _ _ => by simp)

theorem Expr.ite [DecidablePred r] (hr : PrimrecPred r) (he : Expr e) (hf : Expr f) :
    Expr (fun z ρ => if r z then e z ρ else f z ρ) := by
  obtain ⟨u,hu,eu⟩ := he
  obtain ⟨v,hv,ev⟩ := hf
  refine ⟨_,Primrec.ite hr hu hv,fun z ρ => ?_⟩
  by_cases e : r z <;> simp only [e,ite_true,ite_false,eu,ev]

theorem Rel.param (hr : PrimrecPred r) : Rel (fun z _ => r z) := by
  obtain ⟨d,h⟩ := hr
  let _ : DecidablePred r := d
  refine ⟨_,Primrec.ite (show PrimrecPred r from ⟨d,h⟩)
    (Primrec.const truth) (Primrec.const []),fun z ρ => ?_⟩
  by_cases e : r z <;> simp [e]

theorem Rel.top : Rel (fun (_ : α) _ => True) :=
  ⟨_,Primrec.const truth,fun _ _ => by simp⟩

theorem Rel.bot : Rel (fun (_ : α) _ => False) :=
  ⟨_,Primrec.const [],fun _ _ => by simp⟩

theorem Rel.and (hp : Rel P) (hq : Rel Q) : Rel (fun z ρ => P z ρ ∧ Q z ρ) := by
  obtain ⟨s,hs,es⟩ := hp
  obtain ⟨t,ht,et⟩ := hq
  exact ⟨_,both_pr.comp hs ht,fun z ρ => by rw [sat_both,es,et]⟩

theorem Rel.or (hp : Rel P) (hq : Rel Q) : Rel (fun z ρ => P z ρ ∨ Q z ρ) := by
  obtain ⟨s,hs,es⟩ := hp
  obtain ⟨t,ht,et⟩ := hq
  exact ⟨_,Primrec.list_append.comp hs ht,fun z ρ => by rw [sat_append,es,et]⟩

theorem Rel.not (hp : Rel P) : Rel (fun z ρ => ¬ P z ρ) := by
  obtain ⟨s,hs,es⟩ := hp
  exact ⟨_,opposite_pr.comp hs,fun z ρ => by rw [sat_opposite,es]⟩

theorem Rel.imp (hp : Rel P) (hq : Rel Q) : Rel (fun z ρ => P z ρ → Q z ρ) :=
  (hp.not.or hq).congr (fun _ _ => or_iff_not_imp_left.trans (by simp))

theorem Rel.iff (hp : Rel P) (hq : Rel Q) : Rel (fun z ρ => P z ρ ↔ Q z ρ) :=
  ((hp.imp hq).and (hq.imp hp)).congr (fun _ _ => iff_iff_implies_and_implies.symm)

theorem Rel.ite [DecidablePred r] (hr : PrimrecPred r) (hp : Rel P) (hq : Rel Q) :
    Rel (fun z ρ => if r z then P z ρ else Q z ρ) := by
  obtain ⟨s,hs,es⟩ := hp
  obtain ⟨t,ht,et⟩ := hq
  refine ⟨_,Primrec.ite hr hs ht,fun z ρ => ?_⟩
  by_cases e : r z <;> simp only [e,ite_true,ite_false,es,et]

theorem Expr.nonneg (he : Expr e) : Rel (fun z ρ => 0 ≤ e z ρ) := by
  obtain ⟨u,hu,eu⟩ := he
  refine ⟨_,lit_pr.comp ((Primrec.const 0).pair ((Primrec.const true).pair hu)),fun z ρ => ?_⟩
  rw [sat_lit,holds_pos,atom_zero,eu]

theorem Expr.le (he : Expr e) (hf : Expr f) : Rel (fun z ρ => e z ρ ≤ f z ρ) :=
  ((hf.sub he).nonneg).congr (fun _ _ => by omega)

theorem Expr.lt (he : Expr e) (hf : Expr f) : Rel (fun z ρ => e z ρ < f z ρ) :=
  (hf.le he).not.congr (fun _ _ => by omega)

theorem Expr.eq (he : Expr e) (hf : Expr f) : Rel (fun z ρ => e z ρ = f z ρ) :=
  ((he.le hf).and (hf.le he)).congr (fun _ _ => by omega)

theorem Expr.ne (he : Expr e) (hf : Expr f) : Rel (fun z ρ => e z ρ ≠ f z ρ) :=
  (he.eq hf).not

theorem Expr.dvdNat (he : Expr e) (hm : Primrec m) : Rel (fun z ρ => (m z:Int) ∣ e z ρ) := by
  have ra : Rel (fun z ρ => Atom (m z) (e z ρ)) := by
    obtain ⟨u,hu,eu⟩ := he
    refine ⟨_,lit_pr.comp (hm.pair ((Primrec.const true).pair hu)),fun z ρ => ?_⟩
    rw [sat_lit,holds_pos,eu]
  refine (Rel.ite (Primrec.eq.comp hm (Primrec.const 0)) (he.eq (Expr.const 0)) ra).congr ?_
  intro z ρ
  by_cases h : m z = 0 <;> simp [h,Atom]

theorem Expr.dvd (he : Expr e) (ha : Primrec a) : Rel (fun z ρ => a z ∣ e z ρ) := by
  refine (he.dvdNat (Finite.abs_pr.comp ha)).congr ?_
  intro z ρ
  rw [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast,Int.natAbs_dvd_natAbs]

theorem Expr.modEq (he : Expr e) (hf : Expr f) (ha : Primrec a) :
    Rel (fun z ρ => e z ρ % a z = f z ρ % a z) := by
  refine ((he.sub hf).dvd ha).congr ?_
  intro z ρ
  exact Int.dvd_iff_emod_eq_zero.trans Int.emod_eq_emod_iff_emod_sub_eq_zero.symm

end Arena.Presburger
