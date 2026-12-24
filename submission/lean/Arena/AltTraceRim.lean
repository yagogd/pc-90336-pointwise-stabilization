import Arena.AltTraceGuard

/-! A one-sided contact bound guarantees a finite collar test. In the
strict case the needed width is independent of the pinned mask. -/
namespace Arena.Alt.Trace
open Arena.Point Arena.Slope

variable {b c : Field} {a h : Signed} {p q r w D : Nat} {t v X Y : Site}
    {hi : Bool} {f : Face} {m : Int}

theorem Guard.plus (guard : Guard b a X Y r w) (m : Int) :
    Guard b (fun x => a x + m) X Y r w := by
  intro h phys cy edge x hx
  have cmp := guard _ (phys.plus (-m)) (cy.plus (-m)) (by
    intro y lo high
    have := edge y lo high; dsimp only at *; omega) x hx
  dsimp only at *; omega

theorem attained_guard (rim : Point.Rim f hi v) (zero : f.m = 0)
    (pos : if hi then 0 < f.hi else f.lo < 0)
    (af : Affine f.p f.q v a) (phase : PhaseData b c f.p f.q a)
    (rec' : Recurrent c) (no : ¬FullFront c (faceAxis f hi)) (r : Nat) :
    Guard b a f.T (faceAxis f hi) r (radius (faceAxis f hi)) := by
  have ny : faceAxis f hi ≠ O := by
    intro e
    have := faceAxis_sign f hi
    rw [e,dot_symm,dot_zero] at this
    split at this <;> omega
  exact fun _ ph _ edge => upper_guard phase rec' (rim.side_lower af zero pos)
    (rim.side_coercive af zero pos) ny no ph edge

theorem strict_guard (rim : Point.Rim f hi v) (zero : f.m = 0)
    (pos : if hi then 0 < f.hi else f.lo < 0)
    (af : Affine f.p f.q v a) (grad : GradientBound b D) (rates : f.Rates b D)
    (strict : if hi then rates.right < rates.den*f.hi else rates.den*f.lo < rates.left) :
    ∃ w, ∀ r, Guard b a f.T (faceAxis f hi) r w := by
  obtain ⟨w,strict'⟩ := rim.strict_trace af rates zero strict
  obtain ⟨B,hB⟩ := rim.side_lower af zero pos
  refine ⟨w,?_⟩
  intro r G phys cy edge x hx
  apply Int.le_of_not_gt
  intro bad
  obtain ⟨K,hK⟩ := phys.2
  obtain ⟨z,hz,top⟩ := intMax (Side (faceAxis f hi) r) (fun y => G y-a y) x hx
    (K+B) (by intro y hy; have := hB y (by unfold Side at *; omega); have := hK y; omega)
  have positive : a z < G z := by have := top x hx; omega
  have high : (r:Int)+w ≤ projection (faceAxis f hi) z :=
    Int.le_of_not_gt (fun e => Int.not_le_of_gt positive (edge _ hz (Int.le_of_lt e)))
  have d := strict' G phys cy (phys.local.slope grad) r (G z-a z)
    (fun y hy => by have := top y hy; omega) z high
  omega

end Arena.Alt.Trace
