import Arena.FiniteCoverLow
import Arena.FinitePresburgerShape

/-! Effective coverage of all sites, or of each sublevel outside a disk
whose radius may depend on the sublevel. -/

namespace Arena

open Arena.Finite

variable {α : Type} [Primcodable α] {x : α → Presburger.Env → Site}
  {X Y : α → Site} {p q k d r N A : α → Nat} {V ms : α → List Site}
  {xs rs : α → List (Site × Site)} {t : α → ShapeCode} {H : α → Signed}

namespace Presburger

theorem Term.abs_le {e : α → Env → Int} (he : Term e) (hr : Primrec r) :
    Rel (fun z ρ => (e z ρ).natAbs ≤ r z) :=
  (he.abs.le (Term.nat hr)).congr (fun _ _ => Int.ofNat_le)

theorem Place.lane (hx : Place x) (hX : Primrec X) (hY : Primrec Y) (hA : Primrec A) :
    Rel (fun z ρ => Alt.Trace.Lane (X z) (Y z) (A z) (x z ρ)) :=
  ((hx.projection hY).abs_le hA).and ((Term.const 0).le (hx.projection hX))

theorem Place.inCones (hx : Place x) (hs : Primrec xs) (hN : Primrec N) :
    Rel (fun z ρ => ∃ e ∈ xs z, Point.Cone e.1 e.2 (N z) (x z ρ)) := by
  have t : Rel (fun z : α × (Site × Site) => fun ρ =>
      Point.Cone z.2.1 z.2.2 (N z.1) (x z.1 ρ)) :=
    (hx.comp Primrec.fst).cone (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
      (hN.comp Primrec.fst)
  exact t.listAny hs

theorem Place.inLanes (hx : Place x) (hs : Primrec rs) (hA : Primrec A) :
    Rel (fun z ρ => ∃ e ∈ rs z, Alt.Trace.Lane e.1 e.2 (A z) (x z ρ)) := by
  have t : Rel (fun z : α × (Site × Site) => fun ρ =>
      Alt.Trace.Lane z.2.1 z.2.2 (A z.1) (x z.1 ρ)) :=
    (hx.comp Primrec.fst).lane (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
      (hA.comp Primrec.fst)
  exact t.listAny hs

theorem Place.exceptions (hx : Place x) (hm : Primrec ms) (hr : Primrec r) :
    Rel (fun z ρ => Exceptions (ms z) (r z) (x z ρ)) := by
  have box : Rel (fun z ρ => Arena.radius (x z ρ) ≤ r z) :=
    (hx.radius.le (Term.nat hr)).congr (fun _ _ => Int.ofNat_le)
  have strip : Rel (fun z : α × Site => fun ρ =>
      z.2 ≠ O ∧ (Arena.projection z.2 (x z.1 ρ)).natAbs ≤ r z.1) :=
    (Rel.param (Primrec.eq.comp Primrec.snd (Primrec.const O)).not).and
      (((hx.comp Primrec.fst).projection Primrec.snd).abs_le (hr.comp Primrec.fst))
  exact box.or (strip.listAny hm)

theorem sublevelSites {P : α → Site → Prop}
    (hh : Term (fun z ρ => H z (ρ 0,ρ 1))) (h : Rel (fun z ρ => P z (ρ 0,ρ 1))) :
    PrimrecPred (fun z => ∀ M : Int, ∃ R : Nat, ∀ x, R < radius x → H z x ≤ M → P z x) := by
  have cond := ((Term.atIndex 2).lt Place.current.radius).imp ((hh.le (Term.atIndex 3)).imp h)
  refine (((cond.forallAt 1).forallAt 0).existsAt 2).forallEnv.of_eq ?_
  intro z
  change (∀ ρ : Env, ∃ B : Int, ∀ a b, B < (radius (a,b) : Int) → H z (a,b) ≤ ρ 3 →
    P z (a,b)) ↔ _
  constructor
  · intro all m
    obtain ⟨B,hB⟩ := all (fun _ => m)
    exact ⟨B.toNat,fun x hx => hB x.1 x.2 (by change B < (radius x : Int); omega)⟩
  · intro all ρ
    obtain ⟨B,hB⟩ := all (ρ 3)
    exact ⟨B,fun a b h => hB (a,b) (Int.ofNat_lt.mp h)⟩

end Presburger

namespace Finite

open Presburger

theorem coverAll_pr (hs : Primrec xs) (hN : Primrec N) (hm : Primrec ms) (hr : Primrec r) :
    PrimrecPred (fun z => CoverAll (xs z) (N z) (ms z) (r z)) := by
  unfold CoverAll
  apply allSites
  exact (Place.current.inCones hs hN).or (Place.current.exceptions hm hr)

theorem coverLow_term_pr (hh : Term (fun z ρ => H z (ρ 0,ρ 1))) (hs : Primrec xs)
    (hN : Primrec N) (hu : Primrec rs) (hA : Primrec A) :
    PrimrecPred (fun z => CoverLow (H z) (xs z) (N z) (rs z) (A z)) := by
  unfold CoverLow
  apply sublevelSites (H := H) hh
  exact (Place.current.inCones hs hN).or (Place.current.inLanes hu hA)

theorem coverLow_pr (hV : Primrec V) (hk : Primrec k) (ht : Primrec t) (hs : Primrec xs)
    (hN : Primrec N) (hu : Primrec rs) (hA : Primrec A) :
    PrimrecPred (fun z => CoverLow (shapeRead (V z) (k z) (t z)) (xs z) (N z) (rs z) (A z)) :=
  coverLow_term_pr (H := fun z => shapeRead (V z) (k z) (t z))
    (Place.current.shapeRead hV hk ht) hs hN hu hA

end Finite
end Arena
