import Arena.PaperInput
import Arena.Runtime

/-!
Levine, PC-90336 and §9 with the recurrence from Questions. The very
same executable functions are used for computing and for the proofs.
-/
namespace Arena.Questions
open Torus

def decideLevine (a : Rectangle) := Runtime.levine (indexTable a)
def decidePC (z : Request) := Runtime.pc (indexRequest z)
def decideSite (z : Request × Point) := !decidePC z.1

theorem decideLevine_pr : Primrec decideLevine :=
  Runtime.levine_primrec.1.comp indexTable_pr

theorem decidePC_comp : Computable decidePC :=
  Runtime.pc_computable.comp indexRequest_pr.to_comp

theorem decideSite_comp : Computable decideSite :=
  Primrec.not.to_comp.comp (decidePC_comp.comp Computable.fst)

theorem finite_zero_iff (h : Grid) :
    (∀ x, finiteAt h x) ∧ (∃ x, ∀ t, (rounds h t).2 x = 0) ↔ ¬ Explodes h := by
  simp only [finiteAt,rounds_eq]
  constructor
  · rintro ⟨_,x,hx⟩ inf
    obtain ⟨t,ht⟩ := inf x 1
    rw [hx] at ht
    exact Nat.not_succ_le_zero _ ht
  · exact (levine_dichotomy h).resolve_left

theorem levine_correct (a : Rectangle) (hp : 0 < a.1) (hq : 0 < a.2.1)
    (hs : ∀ x, tiled a x ≤ 3) :
    (decideLevine a = true ↔ ∃ m : Nat, 0 < m ∧ ∀ x, infiniteAt (atOrigin a m) x) ∧
    (decideLevine a = false ↔ ∀ m : Nat, 0 < m →
      (∀ x, finiteAt (atOrigin a m) x) ∧ ∃ x, ∀ t, (rounds (atOrigin a m) t).2 x = 0) := by
  simp only [decideLevine,Bool.eq_false_iff,ne_eq,Runtime.levine_iff,stable_eq a hp hq hs,
    infinite_iff,finite_zero_iff,Explosive,not_exists,not_and]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem pc_correct (z : Request) (hp : 0 < z.1.1) (hq : 0 < z.1.2.1) :
    (decidePC z = true ↔ finiteAt (initial z) (0,0)) ∧
    (decidePC z = true ↔ ∃ B : Nat, ∀ x t, (rounds (initial z) t).2 x ≤ B) ∧
    (decidePC z = false ↔ ∀ x, infiniteAt (initial z) x) := by
  rw [← start_eq z hp hq]
  simp only [decidePC,Bool.eq_false_iff,ne_eq,Runtime.pc_correct (indexRequest z),
    not_not,finite_iff,
    rounds_eq,infinite_iff]
  exact ⟨Iff.rfl,pc_uniform _ _,⟨propagates,fun h => h O⟩⟩

theorem site_correct (z : Request × Point) (hp : 0 < z.1.1.1) (hq : 0 < z.1.1.2.1) :
    decideSite z = true ↔ infiniteAt (initial z.1) z.2 := by
  rw [decideSite,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,(pc_correct z.1 hp hq).1,
    finite_iff,not_not,infinite_iff]
  exact ⟨fun h => propagates h _,fun h => propagates h _⟩

theorem levine : Levine := ⟨decideLevine,decideLevine_pr,levine_correct⟩
theorem pc90336 : PC90336 := ⟨decidePC,decidePC_comp,pc_correct⟩
theorem lupercio : Lupercio := ⟨decideSite,decideSite_comp,site_correct⟩

open Encodable in
/-- Each program also has a single code that terminates on every encoded
input. Totality also holds outside the positive-dimension convention. -/
theorem machines :
    (∃ c : Nat.Partrec.Code, ∀ a : Rectangle,
      ∃ t, Nat.Partrec.Code.evaln t c (encode a) = some (encode (decideLevine a))) ∧
    (∃ c : Nat.Partrec.Code, ∀ z : Request,
      ∃ t, Nat.Partrec.Code.evaln t c (encode z) = some (encode (decidePC z))) ∧
    (∃ c : Nat.Partrec.Code, ∀ z : Request × Point,
      ∃ t, Nat.Partrec.Code.evaln t c (encode z) = some (encode (decideSite z))) := by
  obtain ⟨a,ha⟩ := bool_machine decideLevine_pr.to_comp
  obtain ⟨b,hb⟩ := bool_machine decidePC_comp
  obtain ⟨c,hc⟩ := bool_machine decideSite_comp
  exact ⟨⟨a,fun z => (ha z).1⟩,⟨b,fun z => (hb z).1⟩,⟨c,fun z => (hc z).1⟩⟩

#print axioms levine
#print axioms pc90336
#print axioms lupercio
#print axioms machines
end Arena.Questions
