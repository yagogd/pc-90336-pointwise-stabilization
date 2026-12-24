import Arena.Answers
import Arena.Figure
import Arena.SixResult

/-! The two examples in the public statements, with the original
periods rather than the internal predecessor representation. -/
namespace Arena.LevineFigure
open Questions

def table : Rectangle := (99,99,(sample sand 98 98).2.2)

theorem table_eq : tiled table = sand := by
  rw [← raw_eq table (by decide) (by decide)]
  exact Torus.raw_sample (m := 98) (n := 98) axial

theorem figure_rounds : ∀ x, infiniteAt (atOrigin table 5000) x := by
  intro x
  rw [infinite_iff]
  change InfiniteAt (add (tiled table) O 5000) x
  rw [table_eq]
  exact explosion x

theorem figure_levine : decideLevine table = true :=
  (levine_correct table (by decide) (by decide) (table_eq.symm ▸ stable)).1.mpr
    ⟨5000, by decide,figure_rounds⟩

theorem figure_pc : decidePC (table,[(O,5000)]) = false := by
  apply (pc_correct (table,[(O,5000)]) (by decide) (by decide)).2.2.mpr
  have eq : initial (table,[(O,5000)]) = atOrigin table 5000 := by
    funext x
    simp [initial,atOrigin,O]
  rw [eq]
  exact figure_rounds

theorem figure_threshold :
    0 < Runtime.threshold (indexTable table) ∧ Runtime.threshold (indexTable table) ≤ 5000 := by
  apply (Runtime.threshold_exact _ _ (by decide)).mp
  rw [wordExplodes_iff,stable_eq table (by decide) (by decide) (table_eq.symm ▸ stable),table_eq]
  exact explosion

#print axioms figure_levine
#print axioms figure_pc
#print axioms figure_threshold
end Arena.LevineFigure

namespace Arena.Six
open Questions

def rectangle : Rectangle := (2,3,[[3,2,3],[3,3,0]])

theorem original_answers :
    decideLevine rectangle = true ∧
    decidePC (rectangle,[((1,0),1)]) = true ∧
    decidePC (rectangle,[((1,0),2)]) = false :=
  ⟨levine_answer,pc_answers⟩

#print axioms original_answers
end Arena.Six
