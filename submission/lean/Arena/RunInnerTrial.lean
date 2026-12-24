import Arena.RunInnerFits
import Arena.RunShape

/-! Operational descriptions of the trial and wall masks. A plain
panel contributes a single equality of heights. The other contributions
are given by clipped ray masks or by the membership table of a wall. -/
namespace Arena.Runtime
open Arena.Finite Arena.Pinned

variable {p q : Nat} {H : Signed} {bits : Region}

def innerPositive (ns : List Site) (P Q D : Nat) (w : Table) :
    Zone (fun x => 0 < atlasRead ns P Q D w x) :=
  positiveRead (fun z => Place.current.same (Place.const z) ns P Q D) w

def innerWallBit (ns : List Site) (W D N : Nat) (e : Panel) (w : Table) :
    Zone (fun x => wallBit ns W D N e w x = true) :=
  ((Place.current.cone e.X e.Y N).or (innerPositive ns W W D w)).congr
    (fun _ => (wallBit_iff ..).symm)

def innerMask (ns : List Site) (P Q D A : Nat) (rs : Alt.Trace.Rays)
    (base : Zone (fun x => bits x = true)) (w : Table) :
    Zone (fun x => Alt.Trace.mask ns P Q D A rs bits w x = true) := by
  match rs with
  | [] => exact base.congr (by intro ρ; simp [Alt.Trace.mask,Alt.Trace.lanes])
  | u::us =>
    let rs := u::us
    let k := Alt.Trace.period P Q rs
    let read := innerPositive (Alt.Trace.names ns rs) k k (Alt.Trace.depth D A) w
    refine (base.or ((innerLanes rs A).and read)).congr ?_
    intro ρ
    simp only [Alt.Trace.mask,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
    exact Iff.rfl

def innerPlain (hp : 0 < p) (hq : 0 < q) (hH : Height H) (cl : SelectionCode) :
    Zone (fun x => Alt.Trace.base H (plainList (readSelection p q cl)) x = true) := by
  let cell (z : PanelCode × Table) : Zone (fun x =>
      (!(readPanel p q z.1).wall) = true ∧
        H x = (readPanel p q z.1).f x + (readPanel p q z.1).m) := by
    by_cases hw : (readPanel p q z.1).wall = true
    · exact Rel.bot.congr (by intro ρ; simp [hw])
    let f := readPanel_height hp hq z.1
    exact (hH.eq (f.add (Term.const (readPanel p q z.1).m))).congr
      (by intro ρ; simp [Bool.eq_false_iff.mpr hw])
  refine (Rel.listAny cl cell).congr ?_
  intro ρ
  simp only [Alt.Trace.base,plainList,readSelection,List.any_filter,List.any_map,
    Function.comp_def,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq]

def innerTrial (hp : 0 < p) (hq : 0 < q) (cs : List Alt.Trace.RayCode)
    (A : Nat) (ns : List Site) (P Q D : Nat) (hH : Height H) (cl : SelectionCode) (w : Table) :
    Zone (fun x => trial p q cs A ns P Q D H (readSelection p q cl) w x = true) :=
  innerMask ns P Q D A (Alt.Trace.rays p q cs) (innerPlain hp hq hH cl) w

#print axioms innerWallBit
#print axioms innerTrial
end Arena.Runtime
