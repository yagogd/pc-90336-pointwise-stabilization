import Arena.PinWindow

/-! A total finite verifier of cylinder gradients. All four adjacent
differences are tested, including edges which leave a period cell. -/
namespace Arena.Alt.Face
open Arena.Slope

def cylTest (f : Face) (b : Field) (D : Nat) : Bool :=
  (fortSquare (f.p + f.q)).all fun x =>
    [E x,W x,N x,S x].all fun y =>
      f.pairLimit b (regularGradient f.p f.q (D+1)) x y D

variable {f : Face} {b : Field} {g h : Signed} {D : Nat} {n : Int} {x y : Site}

theorem cylTest_sound (per : Axial b f.p f.q) (yes : f.cylTest b D = true) :
    CylGradient b f.T D := by
  apply cylinder_of_regular f.hp f.hq per
  intro g ph cy sl x y edge
  let z := repOf f.p f.q x
  let i := Slope.cell f.p f.q x
  let u := lattice f.p f.q i
  have equ : shift z u = x := move_rep f.hp f.hq x
  have adj : ∃ w ∈ [E z,W z,N z,S z], shift w u = y := by
    obtain ⟨e,w,a,s⟩ := move_succ f.p f.q i z
    change moveBy f.p f.q i z = x at equ
    rw [equ] at e w a s
    rcases edge with rfl|rfl|rfl|rfl
    · exact ⟨E z,by simp,e.symm⟩
    · exact ⟨W z,by simp,w.symm⟩
    · exact ⟨N z,by simp,a.symm⟩
    · exact ⟨S z,by simp,s.symm⟩
  obtain ⟨w,mem,eq⟩ := adj
  have small : z ∈ fortSquare (f.p+f.q) :=
    (mem_fortSquare ..).mpr (by have := rep_radius f.hp f.hq x; unfold radius at this; unfold z; omega)
  simp only [cylTest,List.all_eq_true] at yes
  have bg : Period b u := per.period i.1 i.2
  have h := pairLimit_sound per (yes z small w mem) (ph.move bg) (cy.translate u) (sl.translate u)
  rw [equ,eq] at h
  omega

theorem cylTest_complete (per : Axial b f.p f.q) (grad : CylGradient b f.T D) :
    f.cylTest b D = true := by
  simp only [cylTest,List.all_eq_true]
  intro x _ y mem
  apply pairLimit_complete per
  intro g ph cy
  have edge : Adj x y := by simpa [Adj] using mem
  have := cyl_slope grad ph cy _ _ edge
  omega

theorem cylTest_iff (per : Axial b f.p f.q) :
    f.cylTest b D = true ↔ CylGradient b f.T D :=
  ⟨cylTest_sound per,cylTest_complete per⟩

#print axioms cylTest_iff
end Arena.Alt.Face
