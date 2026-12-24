import Arena.PinJump
import Arena.AltTraceEffective
import Arena.AltSolveBounds

/-! Primitive recursion for pair inequalities and cylinder gradient tests.
The bound used for the cylinder is the explicit regularization bound. -/

namespace Arena.Alt.Face

open Arena.Slope Arena.Finite

variable {α : Type} [Primcodable α] {f : α → Face} {b : α → Field}
  {D : α → Nat} {x y w : α → Site} {n m : α → Int}

theorem pairRadius_pr (a : GeometryPR f) (hx : Primrec x) (hy : Primrec y) :
    Primrec (fun z => (f z).pairRadius (x z) (y z)) :=
  Primrec.nat_add.comp (abs_pr.comp (a.Y_pr hx)) (abs_pr.comp (a.Y_pr hy))

theorem pairLimit_pr (a : GeometryPR f) (hb : Primrec₂ b) (hD : Primrec D)
    (hx : Primrec x) (hy : Primrec y) (hn : Primrec n) :
    Primrec (fun z => (f z).pairLimit (b z) (D z) (x z) (y z) (n z)) := by
  have B := pairRadius_pr a hx hy
  have rad := a.reach_pr (a.collar_pr (cast_pr.comp B))
  have top := Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_mul.comp hD rad)
  unfold pairLimit
  apply Primrec.not.comp
  apply anyLabel_pr top (fortSquare_pr.comp rad)
  have a' : GeometryPR (fun z : α × Table => f z.1) := a.pull Primrec.fst
  have read : Primrec₂ (fun z : α × Table => lookup z.2) := Finite.pull lookup_pr Primrec.snd
  have g := a'.cellField_pr read
  have cmp := (lt_pr.comp (hn.comp Primrec.fst) (sub_pr.comp
    (g.comp Primrec.id (hy.comp Primrec.fst)) (g.comp Primrec.id (hx.comp Primrec.fst)))).decide
  exact Primrec.and.comp cmp
    (a'.windowTest_pr (weaken hb) (hD.comp Primrec.fst) (B.comp Primrec.fst) g)

theorem cylTest_pr (a : GeometryPR f) (hb : Primrec₂ b) (hD : Primrec D) :
    Primrec (fun z => (f z).cylTest (b z) (D z)) := by
  have reg := regularGradient_pr a.hp a.hq (Primrec.succ.comp hD)
  unfold cylTest
  apply Primrec.list_all (fortSquare_pr.comp (Primrec.nat_add.comp a.hp a.hq))
  have adj : Primrec (fun z : α × Site => [E z.2,W z.2,N z.2,S z.2]) :=
    Primrec.list_cons.comp (east_pr.comp Primrec.snd)
      (Primrec.list_cons.comp (west_pr.comp Primrec.snd)
      (Primrec.list_cons.comp (north_pr.comp Primrec.snd)
      (Primrec.list_cons.comp (south_pr.comp Primrec.snd) (Primrec.const []))))
  apply Primrec.list_all adj
  have root : Primrec (fun z : (α × Site) × Site => z.1.1) := Primrec.fst.comp Primrec.fst
  exact pairLimit_pr (a.pull root) (Finite.pull hb root) (reg.comp root)
    (Primrec.snd.comp Primrec.fst) Primrec.snd ((cast_pr.comp hD).comp root)

theorem jumpTest_pr (a : GeometryPR f) (hb : Primrec₂ b) (hD : Primrec D)
    (hw : Primrec w) (hm : Primrec m) :
    Primrec (fun z => (f z).jumpTest (b z) (D z) (w z) (m z)) := by
  unfold jumpTest
  apply Primrec.and.comp (cylTest_pr a hb hD)
  apply Primrec.list_all (fortSquare_pr.comp (Primrec.nat_add.comp a.hp a.hq))
  exact pairLimit_pr (a.pull Primrec.fst) (weaken hb) (hD.comp Primrec.fst)
    (GeometryPR.shift_pr.comp Primrec.snd (hw.comp Primrec.fst)) Primrec.snd
    ((sub_pr.comp (neg_pr.comp hm) (Primrec.const 1)).comp Primrec.fst)

#print axioms cylTest_pr
#print axioms jumpTest_pr

end Arena.Alt.Face
