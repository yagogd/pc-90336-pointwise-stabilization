import Arena.Runtime

/-! Executable regressions for the Presburger backend. The two
parity queries differ only by a unit. The identity has many repetitions
of the very same two columns and then cancels them exactly. -/

namespace Arena.Runtime

private def parity (a : Int) : Bool :=
  @decide _ (someSite (P := fun x => 2 * x.1 = a)
    ((Place.current.fst.scale 2).eq (Term.const a)))

private def cancellation : Bool :=
  let f := Place.current.projection (5,-3)
  let t := f.add (f.add (f.add f))
  @decide _ ((t.sub (f.scale 4)).eq (Term.const 0)).forallEnv

private def lattice (m : Int) : Bool :=
  let u := Place.current.fst
  let v := Place.current.snd
  @decide _ (((u.add v).eq (Term.const 6)).and ((u.sub v).eq (Term.const m))).existsEnv

private def division : Bool :=
  @decide _ ((((Term.atIndex 0).divNat 3).eq (Term.const (-2))).eval (fun _ => -5))

private def sameCode (p : Nat) : Bool :=
  @decide _ ((Place.current.same (Place.const (-1,0)) [(0,1)] p 3 2).eval
    (fun i => if i = 0 then 3 else 0))

/-- info: [false, true, true, false, true, true, true, false] -/
#guard_msgs in
#eval [parity 1, parity (-4), cancellation, lattice 3, lattice 4, division, sameCode 4, sameCode 5]

end Arena.Runtime

/-! Small executable checks at a sharp path length and at each panel
budget. A path of length zero cannot reach the first adjacent row. -/
namespace Arena.Runtime

private def xAxis : Site := (1,0)
private def yAxis : Site := (0,1)
private def zero : Height (fun _ => 0) := Term.const 0
private def one : Height (fun _ => 1) := Term.const 1
private def abscissa : Height (fun x => projection xAxis x) :=
  Place.current.projection xAxis

private def pathsAt (n : Nat) : List Bool :=
  [@decide _ (Panel.drainStep zero zero 1 O yAxis 0 n),
   @decide _ (Panel.spillStep one zero 0 xAxis yAxis 0 0 0 n),
   @decide _ (Panel.crossStep one abscissa 0 xAxis yAxis (-1) 0 0 n)]

private def budgetAt (wall : Bool) (N : Nat) : Bool :=
  Panel.fitsBudget 1 1 [] N ⟨xAxis,yAxis,O,fun _ => 0,0,0,0,wall⟩
    ((0,3,0,0),default,default)

private def frame : Finite.PanelCode := ((xAxis,yAxis),(O,0,[]),(0,0,0,false))
private def proposed : Finite.PanelWitness := ((0,3,0,2),default,default)
private def screen (p : Nat) (N : Nat) (es : List Finite.PanelCode) : Bool :=
  panelsTest (fun _ => 0) p p [] [] 1 default N es [proposed]

-- Empty catalogue, then two incompatible budgets. The period-zero
-- case exercises the same totalization as the original specification.
#guard screen 1 0 []
#guard !(screen 1 12 [frame])
#guard !(screen 0 0 [frame])

-- A sufficient budget lets the containment test run. The two flat
-- profiles violate strict containment at the origin.
#guard !(screen 1 13 [frame])

/-- info: ([false, false, false], [true, true, true]) -/
#guard_msgs in
#eval (pathsAt 0, pathsAt 1)
#guard !(budgetAt false 12) && budgetAt false 13
#guard !(budgetAt true 10) && budgetAt true 11

end Arena.Runtime

/-! The inner check is exercised on deliberately inconsistent candidate data. -/
namespace Arena.Runtime.Smoke
open Arena.Finite

private def envAt (x : Site) : Presburger.Env := fun i => if i = 0 then x.1 else x.2

private def first (u v : Nat) : Bool :=
  @decide _ ((innerPositive [] 1 1 0 [(O,u),(E O,v)]).eval (envAt O))

private def inLane (x : Site) : Bool :=
  @decide _ ((innerMask (bits:=fun _ => false) [] 1 1 0 0 [(E O,N O)]
    (Rel.param (false = true)) [(E O,1)]).eval (envAt x))

private def paidEdge (paid : Bool) : Bool :=
  let e : Pinned.Panel := ⟨O,O,O,fun _ => 0,0,0,0,true⟩
  let edge := innerEdge (H:=fun _ => 0) (bits:=fun _ => paid) (C:=fun _ => false) (e:=e)
    (Term.const 0) (Rel.param (paid = true)) (Term.const 0) (Rel.param (false = true))
    Place.current.E
  @decide _ (edge.eval (envAt O))

private def tiny (ws : List RejectCode) : Bool :=
  innerTest (fun _ => 0) 1 1 [(E O,0)] (fun _ => 0) [] 1 default
    0 [] 0 [] 1 1 0 [] [] 0 0 ws

/-- info: (false, true) -/
#guard_msgs in
#eval (first 0 1, first 1 0)
/-- info: [true, true, false, false, false] -/
#guard_msgs in
#eval [inLane (E O), inLane (E (E O)), inLane O, inLane (W O), inLane (N (E O))]
/-- info: (false, true) -/
#guard_msgs in
#eval (paidEdge false, paidEdge true)

/-- info: (false, false) -/
#guard_msgs in
#eval (tiny [], tiny [default])

end Arena.Runtime.Smoke
