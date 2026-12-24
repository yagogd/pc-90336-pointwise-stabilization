import Arena.PinCylTest
import Arena.AltAxis

/-! A strict backward comparison on a cylinder is witnessed by a single
period displacement. Integer rounding is built into the pair test. -/
namespace Arena.Alt.Face
open Arena.Slope

def jumpTest (f : Face) (b : Field) (D : Nat) (w : Site) (m : Int) : Bool :=
  f.cylTest b D && (fortSquare (f.p + f.q)).all fun x =>
    f.pairLimit b D (shift x w) x (-m-1)

def Jump (f : Face) (b : Field) (w : Site) (m : Int) : Prop :=
  ∀ g, Physical b g → Cyl f.T g → ∀ x, g x + m < g (shift x w)

variable {f : Face} {b : Field} {g h : Signed} {D : Nat} {m : Int} {x y w : Site}

theorem jumpTest_sound (per : Axial b f.p f.q) (yes : f.jumpTest b D w m = true) :
    f.Jump b w m := by
  intro g ph cy x
  simp only [jumpTest,Bool.and_eq_true,List.all_eq_true] at yes
  let z := repOf f.p f.q x
  let i := Slope.cell f.p f.q x
  let u := lattice f.p f.q i
  have equ : shift z u = x := move_rep f.hp f.hq x
  have small : z ∈ fortSquare (f.p+f.q) :=
    (mem_fortSquare ..).mpr (by have := rep_radius f.hp f.hq x; unfold radius at this; unfold z; omega)
  have bg : Period b u := per.period i.1 i.2
  have sl := cyl_slope (cylTest_sound per yes.1) ph cy
  have h := pairLimit_sound per (yes.2 z small) (ph.move bg) (cy.translate u) (sl.translate u)
  rw [shift_assoc,shift_comm w u,← shift_assoc,equ] at h
  omega

theorem jumpTest_complete (per : Axial b f.p f.q) (grad : CylGradient b f.T D)
    (jump : f.Jump b w m) : f.jumpTest b D w m = true := by
  simp only [jumpTest,Bool.and_eq_true,List.all_eq_true]
  refine ⟨cylTest_complete per grad,fun x _ => pairLimit_complete per ?_ _⟩
  intro g ph cy
  have := jump g ph cy x
  omega

#print axioms jumpTest_sound

end Arena.Alt.Face
