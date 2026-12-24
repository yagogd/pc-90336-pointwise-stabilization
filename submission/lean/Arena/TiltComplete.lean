import Arena.TiltLine
import Arena.TiltCorner
import Arena.AltSolve

/-! Completeness of the three finite searches, including all
degeneracies of the convex hull of linked increments. -/
namespace Arena.Alt
open Arena.Slope

theorem solve_complete {a : Input} (he : Explosive (background a)) : solve a = true := by
  obtain ⟨D,d,u⟩ := setting_of_explosive (Nat.succ_pos _) (Nat.succ_pos _)
    (background_axial a) (background_stable a) he
  simp only [solve,Bool.or_eq_true]
  by_cases area : HasArea (background a) (width a) (height a)
  · exact .inl (.inr (u.polygon area))
  by_cases nonzero : ∃ v, Linked (background a) (width a) (height a) v ∧ v ≠ O
  · exact .inr (u.segment_pass area nonzero)
  · exact .inl (.inl ((pointTest_spec a).mpr (u.point
      (fun v lv => Classical.byContradiction (fun e => nonzero ⟨v,lv,e⟩)))))

theorem solve_iff (a : Input) : solve a = true ↔ Explosive (background a) :=
  ⟨solve_sound,solve_complete⟩

end Arena.Alt
