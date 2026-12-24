import Arena.AltTraceHalf

/-! A fixed finite central window extends in both directions precisely
when it has compatible one-sided trials. Completeness uses the given
global gradient bound only on the physical witness. -/
namespace Arena.Alt.Face
open Arena.Slope

variable (f : Face)

def windowTest (b : Field) (D B : Nat) (g : Signed) : Bool :=
  f.risingTest b D B g && f.flip.risingTest b D B g

theorem flip_collar (k : Int) : f.flip.collar k = f.collar k := by
  simp [collar,width,flip,radius]

theorem flip_cyl {h : Signed} (cy : Cyl f.T h) : Cyl f.flip.T h := by
  rw [flip_T]
  exact cy.neg

theorem unflip_cyl {h : Signed} (cy : Cyl f.flip.T h) : Cyl f.T h := by
  rw [flip_T] at cy
  simpa only [Int.neg_neg] using cy.neg

variable {b : Field} {f : Face} {g h : Signed} {D B : Nat} {k : Int}

theorem windowTest_complete (per : Axial b f.p f.q)
    (pat : f.Patch b D (f.collar B) g h) : f.windowTest b D B g = true := by
  simp only [windowTest,Bool.and_eq_true]
  refine ⟨pat.rising per,?_⟩
  apply Patch.rising (h:=h) (f:=f.flip) per
  refine ⟨pat.phys,f.flip_cyl pat.cyl,pat.slope,?_⟩
  intro x hx
  rw [flip_Y,Int.natAbs_neg,flip_collar] at hx
  exact pat.same _ hx

theorem windowTest_sound (per : Axial b f.p f.q) (cy : Cyl f.T g)
    (ok : f.windowTest b D B g = true) :
    ∃ h, Physical b h ∧ Cyl f.T h ∧ ∀ x, (f.Y x).natAbs ≤ B → h x = g x := by
  simp only [windowTest,Bool.and_eq_true] at ok
  obtain ⟨one,two⟩ := ok
  obtain ⟨u,hu,⟨U,up⟩,cu,eu⟩ := rising_half per cy one
  obtain ⟨v,hv,⟨V,vp⟩,cv,ev⟩ := rising_half (f:=f.flip) per (f.flip_cyl cy) two
  have coll : B + f.width ≤ f.collar B := by simp [collar]
  have equal (x : Site) (hx : (f.Y x).natAbs ≤ f.collar B) : v x = g x :=
    ev x (by rw [flip_Y,Int.natAbs_neg,flip_collar]; exact hx)
  let w (x : Site) := if 0 ≤ f.Y x then u x else v x
  have upper (x : Site) (hx : -(f.width:Int) ≤ f.Y x) : w x = u x := by
    unfold w
    split
    · rfl
    · rw [equal x (by omega),eu x (by omega)]
  have lower (x : Site) (hx : f.Y x ≤ f.width) : w x = v x := by
    unfold w
    split
    · rw [equal x (by omega),eu x (by omega)]
    · rfl
  refine ⟨w,⟨?_,max U V,?_⟩,?_,?_⟩
  · intro x
    by_cases large : 0 ≤ f.Y x
    · refine (hu _ large).lift (upper x (by omega)) ?_
      intro y he
      have := f.Y_adj he
      exact Int.le_of_eq (upper y (by omega)).symm
    · refine (hv x (by rw [flip_Y]; omega)).lift (lower x (by omega)) ?_
      intro y he
      have := f.Y_adj he
      exact Int.le_of_eq (lower y (by omega)).symm
  · intro x
    unfold w
    split
    next hx => have := up x hx; omega
    next => have := vp x (by rw [flip_Y]; omega); omega
  · intro x
    unfold w
    rw [Y_cyl,cu,f.unflip_cyl cv]
  · intro x hx
    unfold w
    split
    · exact eu x (by omega)
    · exact equal x (by omega)

#print axioms windowTest_sound
#print axioms windowTest_complete

end Arena.Alt.Face
