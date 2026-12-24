import Arena.PinRegular
import Arena.AltTraceMatch
import Arena.TiltRise

/-! Certified inequalities between two values on a physical cylinder.
The accepted test applies to all witnesses of slope at most D. A failed
test always comes with an actual physical witness, possibly of larger
slope. This asymmetry allows us to certify D with no unknown constants. -/

namespace Arena.Alt.Face
open Arena.Slope

def pairRadius (f : Face) (x y : Site) := (f.Y x).natAbs + (f.Y y).natAbs

def pairLimit (f : Face) (b : Field) (D : Nat) (x y : Site) (n : Int) : Bool :=
  let B := f.pairRadius x y
  let R := f.cellRadius B
  !((labelTables (2*(D*R)) (fortSquare R)).any fun v =>
     decide (n < f.cellField v y - f.cellField v x) && f.windowTest b D B (f.cellField v))

variable {f : Face} {b : Field} {g h : Signed} {D B : Nat} {n : Int} {x y : Site}

theorem finite_window (f : Face) (cy : Cyl f.T h) (sl : SlopeBound h D) (B : Nat) :
    ∃ v ∈ labelTables (2*(D*f.cellRadius B)) (fortSquare (f.cellRadius B)),
      ∀ z, (f.Y z).natAbs ≤ f.collar B → f.cellField v z = h z + (↑(D*f.cellRadius B:Nat) - h O) := by
  obtain ⟨v,hv,eq⟩ := table_signed h (h O) (D*f.cellRadius B) (f.cellRadius B)
    (fun _ hx => bounded_diff sl hx)
  refine ⟨v,hv,fun z hz => ?_⟩
  have e := eq (f.slice z) (f.slice_radius hz)
  rw [slice_eq _ cy] at e
  unfold cellField; omega

theorem pairLimit_sound (per : Axial b f.p f.q) (yes : f.pairLimit b D x y n = true)
    (ph : Physical b h) (cy : Cyl f.T h) (sl : SlopeBound h D) : h y - h x ≤ n := by
  apply Int.le_of_not_gt
  intro bigger
  let B := f.pairRadius x y
  obtain ⟨v,hv,eq⟩ := f.finite_window cy sl B
  let t := (↑(D*f.cellRadius B : Nat) - h O)
  have st : SlopeBound (fun z => h z + t) D := by
    intro w z e; have := sl w z e; dsimp only; omega
  have test := windowTest_complete (f:=f) (B:=B) (g:=f.cellField v) per
    ⟨ph.plus t,cy.plus t,st,fun z hz => (eq z hz).symm⟩
  have lo : B ≤ f.collar B := by simp [collar]; omega
  have lt : n < f.cellField v y - f.cellField v x := by
    have := eq x (by unfold B pairRadius at *; omega)
    have := eq y (by unfold B pairRadius at *; omega)
    omega
  simp only [pairLimit,Bool.not_eq_true',Bool.eq_false_iff] at yes
  apply yes
  apply List.any_eq_true.mpr
  exact ⟨v,hv,Bool.and_eq_true_iff.mpr ⟨decide_eq_true lt,test⟩⟩

theorem pairLimit_complete (per : Axial b f.p f.q)
    (all : ∀ h, Physical b h → Cyl f.T h → h y - h x ≤ n) (D : Nat) :
    f.pairLimit b D x y n = true := by
  unfold pairLimit
  simp only [Bool.not_eq_true',Bool.eq_false_iff]
  intro bad
  obtain ⟨v,_,hit⟩ := List.any_eq_true.mp bad
  have ⟨lt,test⟩ := Bool.and_eq_true_iff.mp hit
  obtain ⟨h,ph,cy,eq⟩ := windowTest_sound per (f.cell_cyl v) test
  have bound := all h ph cy
  rw [eq x (by unfold pairRadius; omega),eq y (by unfold pairRadius; omega)] at bound
  exact Int.not_le_of_gt (of_decide_eq_true lt) bound

end Arena.Alt.Face
