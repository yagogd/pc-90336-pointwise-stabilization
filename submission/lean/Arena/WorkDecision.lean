import Arena.WorkTests
import Arena.PaperInput
import Arena.Runtime

/-!
A corollary of the pointwise decision. The bound here is on the
*length* of every legal word, not its number of visits to a given site.
-/

namespace Arena.Work
open Torus Arena.Finite

def eligible (z : Query) : Bool := atRest z.1 && Runtime.pc z

theorem eligible_comp : Computable eligible :=
  Primrec.and.to_comp.comp (atRest_pr.comp Primrec.fst).to_comp Runtime.pc_computable

theorem eligible_iff (z : Query) : eligible z = true ↔
    Stable (raw z.1) ∧ ¬ InfiniteAt (deposit (raw z.1) z.2) O := by
  rw [eligible,Bool.and_eq_true,atRest_iff,Runtime.pc_correct]

theorem eligible_of_finite (z : Query) (fin : FiniteWork (deposit (raw z.1) z.2)) :
    eligible z = true :=
  (eligible_iff z).mpr ⟨stable_of_finite (raw_axial z.1) (Nat.succ_pos _) fin,finite_pc fin⟩

theorem reject (z : Query) (h : eligible z = true) :
    (¬ FiniteWork (deposit (raw z.1) z.2)) ↔ ∃ w, endless z w = true :=
  endless_iff z ((eligible_iff z).mp h).1 ((eligible_iff z).mp h).2

/-- Try one-step translations from an active source before starting
the unrestricted search. Failure has no semantic consequence. -/
def ray (z : Query) : Bool :=
  (sources z.2).any (fun x => [E O,W O,N O,S O].any
    (fun d => endless z ([x],1,d,0,d,[x],0,1)))

theorem ray_sound {z : Query} (h : eligible z = true) (r : ray z = true) :
    ¬ FiniteWork (deposit (raw z.1) z.2) := by
  obtain ⟨x,_,hit⟩ := List.any_eq_true.mp r
  obtain ⟨d,_,ok⟩ := List.any_eq_true.mp hit
  exact (reject z h).mpr ⟨([x],1,d,0,d,[x],0,1),ok⟩

def total (z : Query) : Bool :=
  if h : eligible z = true then
    if success z (Runtime.batch z) then true
    else if ray z then false
    else Runtime.race (success z) (endless z) (success_iff z) (reject z h)
  else false

theorem total_iff (z : Query) : total z = true ↔ FiniteWork (deposit (raw z.1) z.2) := by
  unfold total
  split
  · rename_i h
    split
    · rename_i yes
      exact iff_of_true rfl ((success_iff z).mpr ⟨_,yes⟩)
    · split
      · exact iff_of_false (by decide) (ray_sound h (by assumption))
      · exact Runtime.race_iff (success_iff z) (reject z h)
  · rename_i fail
    exact iff_of_false (by decide) (fun fin => fail (eligible_of_finite z fin))

theorem total_comp : Computable total := by
  obtain ⟨d,hd,correct⟩ := decideByCertificatesOn
    (P := fun z : Query => FiniteWork (deposit (raw z.1) z.2))
    eligible_comp (Primrec₂.to_comp success_pr) (Primrec₂.to_comp endless_pr)
    (fun z _ => success_iff z) reject
  apply (Primrec.and.to_comp.comp eligible_comp hd).of_eq
  intro z
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true,total_iff]
  exact ⟨fun h => (correct z h.1).mp h.2,fun fin =>
    ⟨eligible_of_finite z fin,(correct z (eligible_of_finite z fin)).mpr fin⟩⟩

end Arena.Work

namespace Arena.Questions
open Torus

def decideWork (z : Request) : Bool := Work.total (indexRequest z)

theorem decideWork_comp : Computable decideWork :=
  Work.total_comp.comp indexRequest_pr.to_comp

theorem work_correct (z : Request) (hp : 0 < z.1.1) (hq : 0 < z.1.2.1) :
    (decideWork z = true ↔ ∃ K : Nat, ∀ w, Legal (initial z) w → w.length ≤ K) ∧
    (decideWork z = true ↔ ∃ w, Legal (initial z) w ∧ ∀ x, chips (initial z) w x ≤ 3) ∧
    (decideWork z = true ↔ (∀ x, tiled z.1 x ≤ 3) ∧
      ∃ t, ∀ x, (rounds (initial z) t).1 x ≤ 3) := by
  have eq := Work.total_iff (indexRequest z)
  rw [start_eq z hp hq] at eq
  refine ⟨eq,eq.trans Work.finite_iff_word,eq.trans ?_⟩
  rw [← start_eq z hp hq,Work.finite_iff_time (raw_axial _) (Nat.succ_pos _)]
  simp only [indexRequest,raw_eq z.1 hp hq,rounds_eq,Stable]

open Encodable in
theorem work_machine :
    ∃ c : Nat.Partrec.Code, ∀ z : Request,
      (∃ t, Nat.Partrec.Code.evaln t c (encode z) = some (encode (decideWork z))) ∧
      ∀ t y, Nat.Partrec.Code.evaln t c (encode z) = some y → y = encode (decideWork z) :=
  bool_machine decideWork_comp

#print axioms work_correct
#print axioms work_machine
#print axioms decideWork_comp
end Arena.Questions
