import Arena.RunAtlas
import Arena.FinitePanel

/-! Heights supplied by the polygon certificate. For the rounded support
a maximizing slope witnesses the lower bound. Every slope is checked
against the strict upper bound. No auxiliary maximum is quantified. -/

namespace Arena.Runtime

open Arena.Presburger (Env)
open Arena.Finite Slope

variable {x : Env → Site} {p q : Nat} {F : Signed}

def Place.support (hx : Place x) (V : List Site) :
    Term (fun ρ => support V (x ρ)) := by
  apply Term.ofGraph
  have some := Rel.listAny (O::V)
    (R := fun n ρ => ρ 0 = Arena.projection n (x (Presburger.tail ρ)))
    (fun n => (Term.atIndex 0).eq (hx.tail.projection n))
  have all := Rel.listAll (O::V)
    (R := fun n ρ => Arena.projection n (x (Presburger.tail ρ)) ≤ ρ 0)
    (fun n => (hx.tail.projection n).le (Term.atIndex 0))
  refine (some.and all).congr ?_
  intro ρ
  constructor
  · rintro ⟨⟨n,hn,eq⟩,le⟩
    obtain ⟨m,hm,hit⟩ := support_hit V (x (Presburger.tail ρ))
    exact Int.le_antisymm (Int.le_trans (Int.le_of_eq hit) (le m hm))
      (Int.le_trans (Int.le_of_eq eq) (support_ge hn _))
  · intro eq
    rw [← eq]
    exact ⟨support_hit ..,fun _ hn => support_ge hn _⟩

def Place.plane (hx : Place x) (V : List Site) (k : Nat) :
    Term (fun ρ => plane V k (x ρ)) := by
  by_cases zero : k = 0
  · exact (Term.const 0).congr (by intro; simp [zero,Finite.plane])
  apply Term.ofGraph
  have a := (Term.atIndex 0).scaleRight k
  have some := Rel.listAny (O::V)
    (R := fun n ρ => ρ 0 * (k:Int) ≤ Arena.projection n (x (Presburger.tail ρ)))
    (fun n => a.le (hx.tail.projection n))
  have all := Rel.listAll (O::V)
    (R := fun n ρ => Arena.projection n (x (Presburger.tail ρ)) < ρ 0 * (k:Int) + k)
    (fun n => (hx.tail.projection n).lt (a.add (Term.nat k)))
  refine (some.and all).congr ?_
  intro ρ
  rw [Finite.plane,Int.ediv_eq_iff_of_pos (show (0:Int) < k by omega)]
  obtain ⟨m,hm,hit⟩ := support_hit V (x (Presburger.tail ρ))
  constructor
  · rintro ⟨⟨n,hn,le⟩,lt⟩
    exact ⟨Int.le_trans le (support_ge hn _),hit.symm ▸ lt m hm⟩
  · rintro ⟨le,lt⟩
    exact ⟨⟨m,hm,hit ▸ le⟩,fun _ hn => Int.lt_of_le_of_lt (support_ge hn _) lt⟩

def Place.shapeOffset (hx : Place x) (t : ShapeCode) :
    Term (fun ρ => shapeOffset t (x ρ)) :=
  (hx.atlasRead t.1 (t.2.1+1) (t.2.2.1+1) t.2.2.2.1 t.2.2.2.2.2).sub (Term.nat t.2.2.2.2.1)

def Place.shapeRead (hx : Place x) (V : List Site) (k : Nat) (t : ShapeCode) :
    Term (fun ρ => shapeRead V k t (x ρ)) :=
  (hx.plane V k).add (hx.shapeOffset t)

def readPanel_height (hp : 0 < p) (hq : 0 < q) (e : PanelCode) :
    Height (readPanel p q e).f :=
  Place.current.phase hp hq e.2.1.1 (unbias e.2.1.2.1 (lookup e.2.1.2.2))

def coercive (X Y : Site) (hF : Height F) (n : Site) :
    Decidable (Point.Coercive (Point.Cone X Y) F n) := by
  have cone := Place.current.cone X Y 0
  have cond := (cone.and (hF.le (Term.atIndex 2))).imp
    ((Place.current.projection n).le (Term.atIndex 3))
  refine transfer (((cond.forallAt 1).forallAt 0).existsAt 3).forallEnv ?_
  change (∀ ρ : Env, ∃ B : Int, ∀ a b, Point.Cone X Y 0 (a,b) ∧ F (a,b) ≤ ρ 2 →
    projection n (a,b) ≤ B) ↔ _
  constructor
  · intro all m
    obtain ⟨B,hB⟩ := all (fun _ => m)
    exact ⟨B,fun x => hB x.1 x.2⟩
  · intro all ρ
    obtain ⟨B,hB⟩ := all (ρ 2)
    exact ⟨B,fun a b => hB (a,b)⟩

#print axioms Place.shapeRead
#print axioms readPanel_height
#print axioms coercive

end Arena.Runtime
