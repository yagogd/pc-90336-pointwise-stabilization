import Arena.RunProject

/-! An executable instance of the Presburger algebra.
The witness of a relation actually stores the formula, rather than a
mere existence theorem about encoded families of formulas. -/

namespace Arena.Runtime

open Arena.Presburger (Env Form Formula Sat value truth both opposite lit put patch
  renameFormula renameForm test someOf
  sat_append sat_lit holds_pos atom_zero
  sat_rename value_rename test_iff sat_someOf
  value_add value_const value_var value_scale value_sub)

structure Rel (P : Env → Prop) where
  code : Formula
  correct : ∀ ρ, Sat code ρ ↔ P ρ

structure Expr (e : Env → Int) where
  code : Form
  correct : ∀ ρ, value code ρ = e ρ

def transfer {p q : Prop} (d : Decidable p) (h : p ↔ q) : Decidable q :=
  match d with
  | .isTrue hp => .isTrue (h.mp hp)
  | .isFalse hp => .isFalse (mt h.mpr hp)

variable {P Q : Env → Prop} {e f : Env → Int}

def Rel.congr (hp : Rel P) (h : ∀ ρ, P ρ ↔ Q ρ) : Rel Q :=
  ⟨hp.code,fun ρ => (hp.correct ρ).trans (h ρ)⟩

def Rel.param (p : Prop) [Decidable p] : Rel (fun _ => p) :=
  if h : p then ⟨truth,fun _ => by simp [h]⟩ else ⟨[],fun _ => by simp [h]⟩

def Rel.top : Rel (fun _ => True) := Rel.param True

def Rel.bot : Rel (fun _ => False) := Rel.param False

def Rel.and (hp : Rel P) (hq : Rel Q) : Rel (fun ρ => P ρ ∧ Q ρ) :=
  ⟨Fast.join hp.code hq.code,fun ρ => by rw [Fast.sat_join,hp.correct,hq.correct]⟩

def Rel.or (hp : Rel P) (hq : Rel Q) : Rel (fun ρ => P ρ ∨ Q ρ) :=
  ⟨hp.code ++ hq.code,fun ρ => by rw [sat_append,hp.correct,hq.correct]⟩

def Rel.not (hp : Rel P) : Rel (fun ρ => ¬ P ρ) :=
  ⟨Fast.negate hp.code,fun ρ => by rw [Fast.sat_negate,hp.correct]⟩

def Rel.imp (hp : Rel P) (hq : Rel Q) : Rel (fun ρ => P ρ → Q ρ) :=
  (hp.not.or hq).congr (fun _ => or_iff_not_imp_left.trans (by simp))

def Rel.iff (hp : Rel P) (hq : Rel Q) : Rel (fun ρ => P ρ ↔ Q ρ) :=
  ((hp.imp hq).and (hq.imp hp)).congr (fun _ => iff_iff_implies_and_implies.symm)

def Rel.ite (p : Prop) [Decidable p] (hp : Rel P) (hq : Rel Q) :
    Rel (fun ρ => if p then P ρ else Q ρ) :=
  if h : p then hp.congr (fun _ => by simp [h]) else hq.congr (fun _ => by simp [h])

def Rel.rename (hp : Rel P) (g : Nat → Nat) : Rel (fun ρ => P (fun i => ρ (g i))) :=
  ⟨renameFormula g hp.code,fun _ => (sat_rename ..).trans (hp.correct _)⟩

def Rel.tail (hp : Rel P) : Rel (fun ρ => P (Presburger.tail ρ)) :=
  hp.rename Nat.succ

def Rel.existsAt (hp : Rel P) (i : Nat) : Rel (fun ρ => ∃ a, P (put ρ i a)) :=
  ⟨Fast.cut i hp.code,fun ρ => by simp only [Fast.sat_cut,hp.correct]⟩

def Rel.forallAt (hp : Rel P) (i : Nat) : Rel (fun ρ => ∀ a, P (put ρ i a)) :=
  (hp.not.existsAt i).not.congr (fun _ => by simp)

def Rel.existsHead (hp : Rel P) : Rel (fun ρ => ∃ a, P (Presburger.push ρ a)) :=
  (hp.existsAt 0).rename Nat.pred

def Rel.forallHead (hp : Rel P) : Rel (fun ρ => ∀ a, P (Presburger.push ρ a)) :=
  (hp.forallAt 0).rename Nat.pred

def Rel.existsMany (hp : Rel P) (is : List Nat) : Rel (fun ρ => ∃ σ, P (patch ρ is σ)) :=
  ⟨Fast.block is hp.code,fun _ => by simp only [Fast.sat_block,hp.correct]⟩

def Rel.forallMany (hp : Rel P) (is : List Nat) : Rel (fun ρ => ∀ σ, P (patch ρ is σ)) :=
  (hp.not.existsMany is).not.congr (fun _ => by simp)

def Rel.eval (hp : Rel P) (ρ : Env) : Decidable (P ρ) :=
  transfer (inferInstanceAs (Decidable (test hp.code ρ = true))) (test_iff.trans (hp.correct ρ))

def Rel.existsEnv (hp : Rel P) : Decidable (∃ ρ, P ρ) :=
  transfer (inferInstanceAs (Decidable (Fast.check hp.code = true)))
    ((Fast.check_iff _).trans (exists_congr hp.correct))

def Rel.forallEnv (hp : Rel P) : Decidable (∀ ρ, P ρ) :=
  let _ := hp.not.existsEnv
  transfer (inferInstance : Decidable (¬ ∃ ρ, ¬ P ρ)) (by simp)

variable {β : Type} {R : β → Env → Prop}

def Rel.listAll (xs : List β) (h : ∀ b, Rel (R b)) : Rel (fun ρ => ∀ b ∈ xs, R b ρ) :=
  ⟨Fast.allOf (xs.map (fun b => (h b).code)),fun ρ => by
    simp only [Fast.sat_allOf,List.forall_mem_map,Rel.correct]⟩

def Rel.listAny (xs : List β) (h : ∀ b, Rel (R b)) : Rel (fun ρ => ∃ b ∈ xs, R b ρ) := by
  refine ⟨someOf (xs.map (fun b => (h b).code)),fun ρ => ?_⟩
  rw [sat_someOf]
  constructor
  · rintro ⟨s,m,t⟩
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp m
    exact ⟨b,hb,((h b).correct ρ).mp t⟩
  · rintro ⟨b,m,t⟩
    exact ⟨_,List.mem_map.mpr ⟨b,m,rfl⟩,((h b).correct ρ).mpr t⟩

def Expr.congr (he : Expr e) (h : ∀ ρ, e ρ = f ρ) : Expr f :=
  ⟨he.code,fun ρ => (he.correct ρ).trans (h ρ)⟩

def Expr.const (a : Int) : Expr (fun _ => a) := ⟨Linear.const a,fun _ => value_const⟩

def Expr.atIndex (i : Nat) : Expr (fun ρ => ρ i) := ⟨Linear.var i,fun _ => value_var⟩

def Expr.rename (he : Expr e) (g : Nat → Nat) : Expr (fun ρ => e (fun i => ρ (g i))) :=
  ⟨renameForm g he.code,fun _ => (value_rename ..).trans (he.correct _)⟩

def Expr.add (he : Expr e) (hf : Expr f) : Expr (fun ρ => e ρ + f ρ) :=
  ⟨Linear.add he.code hf.code,fun _ => by rw [value_add,he.correct,hf.correct]⟩

def Expr.sub (he : Expr e) (hf : Expr f) : Expr (fun ρ => e ρ - f ρ) :=
  ⟨Linear.sub he.code hf.code,fun _ => by rw [value_sub,he.correct,hf.correct]⟩

def Expr.scale (he : Expr e) (a : Int) : Expr (fun ρ => a * e ρ) :=
  ⟨Linear.scale a he.code,fun _ => by rw [value_scale,he.correct]⟩

def Expr.scaleRight (he : Expr e) (a : Int) : Expr (fun ρ => e ρ * a) :=
  (he.scale a).congr (fun _ => Int.mul_comm ..)

def Expr.neg (he : Expr e) : Expr (fun ρ => -e ρ) :=
  (he.scale (-1)).congr (fun _ => by simp)

def Expr.nonneg (he : Expr e) : Rel (fun ρ => 0 ≤ e ρ) :=
  ⟨lit (0,true,he.code),fun _ => by rw [sat_lit,holds_pos,atom_zero,he.correct]⟩

def Expr.le (he : Expr e) (hf : Expr f) : Rel (fun ρ => e ρ ≤ f ρ) :=
  (hf.sub he).nonneg.congr (fun _ => by omega)

def Expr.lt (he : Expr e) (hf : Expr f) : Rel (fun ρ => e ρ < f ρ) :=
  (hf.le he).not.congr (fun _ => by omega)

def Expr.eq (he : Expr e) (hf : Expr f) : Rel (fun ρ => e ρ = f ρ) :=
  ((he.le hf).and (hf.le he)).congr (fun _ => by omega)

def Expr.ne (he : Expr e) (hf : Expr f) : Rel (fun ρ => e ρ ≠ f ρ) := (he.eq hf).not

def Expr.dvdNat (he : Expr e) (m : Nat) : Rel (fun ρ => (m:Int) ∣ e ρ) := by
  have ra : Rel (fun ρ => Presburger.Atom m (e ρ)) :=
    ⟨lit (m,true,he.code),fun _ => by rw [sat_lit,holds_pos,he.correct]⟩
  refine (Rel.ite (m = 0) (he.eq (Expr.const 0)) ra).congr ?_
  intro ρ
  by_cases h : m = 0 <;> simp [h,Presburger.Atom]

def Expr.dvd (he : Expr e) (a : Int) : Rel (fun ρ => a ∣ e ρ) :=
  (he.dvdNat a.natAbs).congr (fun _ => by
    rw [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast,Int.natAbs_dvd_natAbs])

end Arena.Runtime
