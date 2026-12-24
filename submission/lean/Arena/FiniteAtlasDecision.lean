import Arena.FiniteAtlasYes
import Arena.AltAtlasResult

/-! The positive search is complete even without the explosive guard.
Only a negative certificate on the residual explosive class remains
in the fixed-pin reduction. -/

namespace Arena.Finite

open Torus

theorem atlasYes_iff (z : Probe) : Possible z ↔ ∃ w, atlasYes z w = true := by
  constructor
  · intro yes
    refine atlasYes_complete yes ?_
    intro u hu
    exact Alt.atlas_for_list (Nat.succ_pos _) (Nat.succ_pos _) (background_axial z.1.1)
      (background_stable z.1.1) z.1.2 (sources z.1.2) hu
  · rintro ⟨w,hw⟩
    exact atlasYes_sound hw

theorem pc_of_rejections {β : Type} [Primcodable β] (lev : LevineProblem)
    {no : Probe → β → Bool} (hn : Computable₂ no)
    (sn : ∀ z, Eligible z → (¬ Possible z ↔ ∃ w, no z w = true)) : PCProblem raw :=
  (pinDecision_of_certificates lev (Primrec₂.to_comp atlasYes_pr) hn
    (fun z _ => atlasYes_iff z) sn).pc lev

end Arena.Finite
