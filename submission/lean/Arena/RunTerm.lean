import Arena.RunLogic

/-! Integer-valued Presburger functions. Affine expressions stay affine
and are substituted directly into a formula. General graphs are composed
by a single quantified equality per argument. -/

namespace Arena.Runtime

open Arena.Presburger (Env Form Formula Sat value renameFormula renameForm
  sat_rename value_rename holds_replace)

private def substitute (s : Formula) (f : Form) : Formula :=
  renameFormula Nat.pred (s.map fun c =>
    c.map (Presburger.replace 0 (1,renameForm Nat.succ f)))

private theorem sat_substitute (s : Formula) (f : Form) (ρ : Env) :
    Sat (substitute s f) ρ ↔ Sat s (Presburger.push ρ (value f ρ)) := by
  let σ : Env := fun i => ρ i.pred
  let w : Presburger.Candidate := (1,renameForm Nat.succ f)
  have he : value w.2 σ = (w.1:Int) * value f ρ := by
    simp [w,value_rename,σ]
  rw [substitute,sat_rename]
  constructor
  · rintro ⟨c,m,h⟩
    obtain ⟨b,mb,rfl⟩ := List.mem_map.mp m
    exact ⟨b,mb,fun l ml => (holds_replace (i:=0) (by exact Nat.zero_lt_one) he).mp
      (h _ (List.mem_map.mpr ⟨l,ml,rfl⟩))⟩
  · rintro ⟨c,m,h⟩
    refine ⟨_,List.mem_map.mpr ⟨c,m,rfl⟩,fun l ml => ?_⟩
    obtain ⟨b,mb,rfl⟩ := List.mem_map.mp ml
    exact (holds_replace (i:=0) (by exact Nat.zero_lt_one) he).mpr (h b mb)

inductive Term (e : Env → Int) where
  | linear (a : Expr e)
  | ofGraph (g : Rel (fun ρ => e (Presburger.tail ρ) = ρ 0))

variable {e f : Env → Int} {P : Env → Prop}

def Expr.term (he : Expr e) : Term e := .linear he

def Term.graph (he : Term e) : Rel (fun ρ => e (Presburger.tail ρ) = ρ 0) :=
  match he with
  | .linear a => (a.rename Nat.succ).eq (Expr.atIndex 0)
  | .ofGraph g => g

def Term.congr (he : Term e) (h : ∀ ρ, e ρ = f ρ) : Term f :=
  match he with
  | .linear a => .linear (a.congr h)
  | .ofGraph g => .ofGraph (g.congr (fun _ => by rw [h]))

def Term.rename (he : Term e) (g : Nat → Nat) : Term (fun ρ => e (fun i => ρ (g i))) :=
  match he with
  | .linear a => .linear (a.rename g)
  | .ofGraph h => .ofGraph ((h.rename (fun i => if i = 0 then 0 else g i.pred + 1)).congr
      (fun _ => Iff.rfl))

def Term.tail (he : Term e) : Term (fun ρ => e (Presburger.tail ρ)) := he.rename Nat.succ

def Term.bind (he : Term e) {R : Env → Int → Prop}
    (hr : Rel (fun ρ => R (Presburger.tail ρ) (ρ 0))) : Rel (fun ρ => R ρ (e ρ)) :=
  match he with
  | .linear a => ⟨substitute hr.code a.code,fun ρ => by
      rw [sat_substitute,hr.correct]
      simp only [Presburger.tail_push,Presburger.push_head,a.correct]⟩
  | .ofGraph g => (g.and hr).existsHead.congr (fun _ => by simp)

def Term.const (a : Int) : Term (fun _ => a) := (Expr.const a).term

def Term.nat (n : Nat) : Term (fun _ => (n:Int)) := Term.const n

def Term.atIndex (i : Nat) : Term (fun ρ => ρ i) := (Expr.atIndex i).term

def Term.relate (he : Term e) (hf : Term f) (op : Int → Int → Prop)
    (hop : Rel (fun ρ => op (ρ 1) (ρ 0))) : Rel (fun ρ => op (e ρ) (f ρ)) :=
  he.bind (R := fun ρ x => op x (f ρ)) (hf.tail.bind (R := fun ρ y => op (ρ 0) y) hop)

def Term.binary (he : Term e) (hf : Term f) (op : Int → Int → Int)
    (hop : Rel (fun ρ => op (ρ 1) (ρ 0) = ρ 2)) : Term (fun ρ => op (e ρ) (f ρ)) :=
  .ofGraph (he.tail.bind (R := fun ρ x => op x (f (Presburger.tail ρ)) = ρ 0)
    (hf.tail.tail.bind (R := fun ρ y => op (ρ 0) y = ρ 1) hop))

def Term.unary (he : Term e) (op : Int → Int) (hop : Rel (fun ρ => op (ρ 0) = ρ 1)) :
    Term (fun ρ => op (e ρ)) :=
  .ofGraph (he.tail.bind (R := fun ρ x => op x = ρ 0) hop)

def Term.le (he : Term e) (hf : Term f) : Rel (fun ρ => e ρ ≤ f ρ) :=
  match he,hf with
  | .linear a,.linear b => a.le b
  | _,_ => he.relate hf (· ≤ ·) ((Expr.atIndex 1).le (Expr.atIndex 0))

def Term.lt (he : Term e) (hf : Term f) : Rel (fun ρ => e ρ < f ρ) :=
  match he,hf with
  | .linear a,.linear b => a.lt b
  | _,_ => he.relate hf (· < ·) ((Expr.atIndex 1).lt (Expr.atIndex 0))

def Term.eq (he : Term e) (hf : Term f) : Rel (fun ρ => e ρ = f ρ) :=
  match he,hf with
  | .linear a,.linear b => a.eq b
  | _,_ => he.relate hf (· = ·) ((Expr.atIndex 1).eq (Expr.atIndex 0))

def Term.ne (he : Term e) (hf : Term f) : Rel (fun ρ => e ρ ≠ f ρ) := (he.eq hf).not

def Term.add (he : Term e) (hf : Term f) : Term (fun ρ => e ρ + f ρ) :=
  match he,hf with
  | .linear a,.linear b => .linear (a.add b)
  | _,_ => he.binary hf (· + ·) (((Expr.atIndex 1).add (Expr.atIndex 0)).eq (Expr.atIndex 2))

def Term.sub (he : Term e) (hf : Term f) : Term (fun ρ => e ρ - f ρ) :=
  match he,hf with
  | .linear a,.linear b => .linear (a.sub b)
  | _,_ => he.binary hf (· - ·) (((Expr.atIndex 1).sub (Expr.atIndex 0)).eq (Expr.atIndex 2))

def Term.neg (he : Term e) : Term (fun ρ => -e ρ) :=
  match he with
  | .linear a => .linear a.neg
  | _ => he.unary (fun x => -x) ((Expr.atIndex 0).neg.eq (Expr.atIndex 1))

def Term.scale (he : Term e) (a : Int) : Term (fun ρ => a * e ρ) :=
  match he with
  | .linear b => .linear (b.scale a)
  | _ => he.unary (fun x => a*x) (((Expr.atIndex 0).scale a).eq (Expr.atIndex 1))

def Term.scaleRight (he : Term e) (a : Int) : Term (fun ρ => e ρ * a) :=
  (he.scale a).congr (fun _ => Int.mul_comm ..)

def Term.dvd (he : Term e) (a : Int) : Rel (fun ρ => a ∣ e ρ) :=
  match he with
  | .linear b => b.dvd a
  | _ => he.bind (R := fun _ x => a ∣ x) ((Expr.atIndex 0).dvd a)

def Term.modEq (he : Term e) (hf : Term f) (a : Int) :
    Rel (fun ρ => e ρ % a = f ρ % a) :=
  ((he.sub hf).dvd a).congr (fun _ =>
    Int.dvd_iff_emod_eq_zero.trans Int.emod_eq_emod_iff_emod_sub_eq_zero.symm)

def Term.ite [∀ ρ, Decidable (P ρ)] (hp : Rel P) (he : Term e) (hf : Term f) :
    Term (fun ρ => if P ρ then e ρ else f ρ) :=
  .ofGraph (((hp.tail.and he.graph).or (hp.tail.not.and hf.graph)).congr (fun ρ => by
    by_cases h : P (Presburger.tail ρ) <;> simp [h]))

def Term.max (he : Term e) (hf : Term f) : Term (fun ρ => max (e ρ) (f ρ)) :=
  (Term.ite (he.le hf) hf he).congr (fun _ => by split <;> omega)

def Term.min (he : Term e) (hf : Term f) : Term (fun ρ => min (e ρ) (f ρ)) :=
  (Term.ite (he.le hf) he hf).congr (fun _ => by split <;> omega)

def Term.abs (he : Term e) : Term (fun ρ => ((e ρ).natAbs : Int)) :=
  (he.max he.neg).congr (fun _ => by omega)

def Term.abs_le (he : Term e) (r : Nat) : Rel (fun ρ => (e ρ).natAbs ≤ r) :=
  (((Term.const (-(r:Int))).le he).and (he.le (Term.nat r))).congr (fun _ => by omega)

def Term.toNat (he : Term e) : Term (fun ρ => ((e ρ).toNat : Int)) :=
  (he.max (Term.const 0)).congr (fun _ => by omega)

def Term.divNat (he : Term e) (d : Nat) : Term (fun ρ => e ρ / (d : Int)) := by
  by_cases h : d = 0
  · exact (Term.const 0).congr (fun _ => by simp [h])
  by_cases one : d = 1
  · exact he.congr (fun _ => by simp [one])
  have yk := (Expr.atIndex 1).scaleRight d
  exact he.unary (fun x => x / (d : Int))
    (((yk.le (Expr.atIndex 0)).and ((Expr.atIndex 0).lt (yk.add (Expr.const d)))).congr
      (fun _ => (Int.ediv_eq_iff_of_pos (show 0 < (d : Int) by omega)).symm))

def Term.modNat (he : Term e) (d : Nat) : Term (fun ρ => e ρ % (d : Int)) :=
  (he.sub ((he.divNat d).scale d)).congr (fun _ => by rw [Int.mul_ediv_self]; omega)

end Arena.Runtime
