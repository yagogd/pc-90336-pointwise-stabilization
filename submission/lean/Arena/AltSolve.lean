import Arena.AltSolveAxis

/-! The three branches of the finite decision procedure all imply
explosion. The Lipschitz bound is fixed before any geometric search. -/
namespace Arena.Alt
open Arena.Point Arena.Slope

variable {b : Field} {f : Face} {D p q R : Nat} {V : List Site}

theorem accepted_sound (per : Axial b p q) (stable : Stable b)
    (yes : Accepted p q R V (fun f => f.faceTest b D) (pairOK b)) :
    PolygonTests b p q V D R := by
  constructor
  · intro f grid small facet
    have pb : Axial b f.p f.q := by rw [grid.1,grid.2]; exact per
    exact Face.faceTest_sound pb (yes.faces f grid small facet)
  · intro f g v hi grid sf sg vertex
    have pb : Axial b f.p f.q := by rw [grid.1,grid.2]; exact per
    obtain ⟨a,af,pre⟩ := pairOK_sound D pb stable vertex (yes.corners f g v hi grid sf sg vertex)
    rw [grid.1,grid.2] at af
    exact ⟨a,af,pre⟩

theorem polygonOK_regular (hp : 0 < p) (hq : 0 < q) (per : Axial b p q)
    (stable : Stable b) (yes : polygonOK b p q R = true) :
    ∃ C, RegularGrowth b (regularGradient p q (R+1)) R C := by
  obtain ⟨V,plane,bound,acc⟩ := polygonScan_iff.mp yes
  exact (accepted_sound per stable acc).regular plane bound hp hq per

theorem segmentOK_regular (per : Axial b p q) (yes : segmentOK b p q R = true) :
    ∃ C, RegularGrowth b (regularGradient p q (R+1)) R C := by
  obtain ⟨f,s,front,back,ends⟩ := segmentScan_iff.mp yes
  have pb : Axial b f.p f.q := by rw [s.grid.1,s.grid.2]; exact per
  have rev : Axial b (backFace f).p (backFace f).q := pb
  have tests : SegmentTests b (regularGradient p q (R+1)) f :=
    ⟨s.zero,Face.faceTest_sound pb front,Face.faceTest_sound rev back,
      fun hi => sideOK_sound pb s (ends hi)⟩
  exact tests.regular pb s.bound

theorem scans_sound (hp : 0 < p) (hq : 0 < q) (per : Axial b p q) (stable : Stable b)
    (yes : polygonOK b p q R = true ∨ segmentOK b p q R = true) : Explosive b := by
  obtain ⟨C,h⟩ := yes.elim (polygonOK_regular hp hq per stable) (segmentOK_regular per)
  exact (explosive_iff_drop stable).mpr ⟨_,regular_to_drop hp hq per stable h⟩

theorem solve_sound {a : Input} (yes : solve a = true) : Explosive (background a) := by
  simp only [solve,Bool.or_eq_true,or_assoc] at yes
  rcases yes with point|other
  · exact (pointTest_sound point).2
  · exact scans_sound (Nat.succ_pos _) (Nat.succ_pos _) (background_axial a)
      (background_stable a) other

#print axioms solve_sound

end Arena.Alt
