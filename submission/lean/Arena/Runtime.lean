import Arena.RunDecision
import Arena.RunPolygon
import Arena.Original

/-! Concrete executable functions for both problems. The general
procedures are intended as computability witnesses. Resource use can
be enormous outside the certified early cases. -/
namespace Arena.Runtime
open Arena.Torus

def verifier : Verifier := ⟨polygon,polygon_eq⟩

/-- PC-90336. True means stabilization, for this exact list of deposits. -/
def pc : Query → Bool := verifier.rawDecision

theorem pc_computable : Computable pc := verifier.effective

theorem pc_correct : DecidesPC raw pc := verifier.raw_correct

/-- Lupercio §9. True means unboundedly many visits to the supplied site. -/
def atSite (z : Query × Site) : Bool := !pc z.1

theorem site_computable : Computable atSite :=
  Primrec.not.to_comp.comp (pc_computable.comp Computable.fst)

theorem site_correct (z : Query × Site) :
    atSite z = true ↔ ∀ k : Nat, 1 ≤ k → ∃ w,
      Legal (deposit (raw z.1.1) z.1.2) w ∧ k ≤ visits w z.2 := by
  rw [atSite,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,pc_correct,not_not,all_positive_iff]
  exact ⟨fun h => propagates h _,fun h => propagates h _⟩

def levineBasis (u : Skew.Data) : Bool := Skew.validStable u && levine (Skew.rectify u)
def pcBasis (z : Skew.Request) : Bool := Skew.valid z.1 && pc (Skew.query z)

theorem basis_primrec : Primrec levineBasis :=
  Primrec.and.comp Skew.validStable_pr (levine_primrec.1.comp Skew.rectify_pr)

theorem basis_computable : Computable pcBasis :=
  Primrec.and.to_comp.comp (Skew.valid_pr.comp Primrec.fst).to_comp
    (pc_computable.comp Skew.query_pr.to_comp)

theorem levineBasis_correct (u : Skew.Data) : levineBasis u = true ↔ Skew.ExplosiveTable u := by
  rw [levineBasis,Bool.and_eq_true,levine_primrec.2,Skew.explosiveTable_iff]

theorem pcBasis_correct (z : Skew.Request) : pcBasis z = true ↔ Skew.Settles z := by
  rw [pcBasis,Bool.and_eq_true,pc_correct,Skew.settles_iff]

/-- Joint statement about the actual functions in this module. -/
theorem decisions :
    (Primrec levine ∧ ∀ a : Input, levine a = true ↔
      ∃ m : Nat, 0 < m ∧ ∀ x : Site, ∀ k : Nat,
        ∃ w, Legal (add (background a) O m) w ∧ k ≤ visits w x) ∧
    (Computable pc ∧ ∀ z : Query, pc z = true ↔
      ¬ ∀ k : Nat, ∃ t, k ≤ count (deposit (raw z.1) z.2) t O) :=
  ⟨levine_primrec,pc_computable,pc_correct⟩

open Encodable in
theorem machines :
    (∃ c : Nat.Partrec.Code, ∀ a : Input,
      (∃ t, Nat.Partrec.Code.evaln t c (encode a) = some (encode (levine a))) ∧
      ∀ t y, Nat.Partrec.Code.evaln t c (encode a) = some y → y = encode (levine a)) ∧
    (∃ c : Nat.Partrec.Code, ∀ z : Query,
      (∃ t, Nat.Partrec.Code.evaln t c (encode z) = some (encode (pc z))) ∧
      ∀ t y, Nat.Partrec.Code.evaln t c (encode z) = some y → y = encode (pc z)) :=
  ⟨bool_machine levine_primrec.1.to_comp,bool_machine pc_computable⟩

#print axioms decisions
#print axioms machines
#print axioms site_computable
#print axioms site_correct
#print axioms basis_primrec
#print axioms basis_computable
#print axioms levineBasis_correct
#print axioms pcBasis_correct
end Arena.Runtime
