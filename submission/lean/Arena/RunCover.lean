import Arena.RunShape
import Arena.FiniteCoverLow

/-! Executable coverage checks, with exactly the original order of
quantification in the sublevel condition. -/

namespace Arena.Runtime

open Arena.Presburger (Env)
open Arena.Finite

variable {x : Env → Site} {H : Signed}

def Place.lane (hx : Place x) (X Y : Site) (A : Nat) :
    Rel (fun ρ => Alt.Trace.Lane X Y A (x ρ)) :=
  ((hx.projection Y).abs_le A).and ((Term.const 0).le (hx.projection X))

def Place.inCones (hx : Place x) (xs : List (Site × Site)) (N : Nat) :
    Rel (fun ρ => ∃ e ∈ xs, Point.Cone e.1 e.2 N (x ρ)) :=
  Rel.listAny xs (R := fun e ρ => Point.Cone e.1 e.2 N (x ρ))
    (fun e => hx.cone e.1 e.2 N)

def Place.inLanes (hx : Place x) (rs : List (Site × Site)) (A : Nat) :
    Rel (fun ρ => ∃ e ∈ rs, Alt.Trace.Lane e.1 e.2 A (x ρ)) :=
  Rel.listAny rs (R := fun e ρ => Alt.Trace.Lane e.1 e.2 A (x ρ))
    (fun e => hx.lane e.1 e.2 A)

def Place.exceptions (hx : Place x) (ms : List Site) (r : Nat) :
    Rel (fun ρ => Exceptions ms r (x ρ)) := by
  have box : Rel (fun ρ => Arena.radius (x ρ) ≤ r) :=
    (hx.radius.le (Term.nat r)).congr (fun _ => Int.ofNat_le)
  exact box.or (Rel.listAny ms
    (R := fun n ρ => n ≠ O ∧ (Arena.projection n (x ρ)).natAbs ≤ r)
    (fun n => (Rel.param (n ≠ O)).and ((hx.projection n).abs_le r)))

def sublevelSites {P : Site → Prop} (hh : Height H) (h : Zone P) :
    Decidable (∀ M : Int, ∃ R : Nat, ∀ x, R < radius x → H x ≤ M → P x) := by
  have cond := ((Term.atIndex 2).lt Place.current.radius).imp ((hh.le (Term.atIndex 3)).imp h)
  refine transfer (((cond.forallAt 1).forallAt 0).existsAt 2).forallEnv ?_
  change (∀ ρ : Env, ∃ B : Int, ∀ a b, B < (radius (a,b) : Int) → H (a,b) ≤ ρ 3 →
    P (a,b)) ↔ _
  constructor
  · intro all m
    obtain ⟨B,hB⟩ := all (fun _ => m)
    exact ⟨B.toNat,fun x hx => hB x.1 x.2 (by change B < (radius x : Int); omega)⟩
  · intro all ρ
    obtain ⟨B,hB⟩ := all (ρ 3)
    exact ⟨B,fun a b h => hB (a,b) (Int.ofNat_lt.mp h)⟩

def coverAll (xs : List (Site × Site)) (N : Nat) (ms : List Site) (r : Nat) :
    Decidable (CoverAll xs N ms r) := by
  unfold CoverAll
  apply allSites
  exact (Place.current.inCones xs N).or (Place.current.exceptions ms r)

def coverLow (hh : Height H) (xs : List (Site × Site)) (N : Nat)
    (rs : List (Site × Site)) (A : Nat) : Decidable (CoverLow H xs N rs A) := by
  unfold CoverLow
  apply sublevelSites (H := H) hh
  exact (Place.current.inCones xs N).or (Place.current.inLanes rs A)

#print axioms coverAll
#print axioms coverLow

end Arena.Runtime
