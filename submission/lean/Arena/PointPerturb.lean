import Arena.PointLinked
import Arena.TiltZero
import Arena.TiltStop

/-!
Lexicographic perturbation of a support direction at a band endpoint.
Only integral companions of the current phase constrain the new polar
direction. A collinear linked increment can lie beyond a band endpoint.
-/
namespace Arena.Point

open Arena.Slope

variable {b c : Field} {V : List Site} {f g : Face} {p q D : Nat} {hi : Bool}
    {i v w t s : Site} {k : Int} {a d : Signed}

theorem polar_of_mates (af : Affine p q v a) (phase : PhaseData b c p q a)
    (bound : ∀ w, Mate b p q a w → dot w i ≤ dot v i) : Polar c (lattice p q i) := by
  intro n pos front
  have ne : n ≠ O := fun e => by simp [e,projection,O] at pos
  obtain ⟨F,aF,quota⟩ := front_labels phase front ne
  change 0 < dot n (lattice p q i) at pos
  rw [physical_as_index] at pos
  obtain ⟨w,mw,gt⟩ := quota_mate phase.hp phase.hq af aF quota pos
  exact Int.not_le_of_gt gt (bound w mw)

theorem perturb_support (u : Setting b p q D d) (af : Affine p q v a)
    (h : NormalAt b p q a v i) (s : Site) :
    ∃ B : Int, ∀ w, Options b p q a w → (dot w i = dot v i → dot w s ≤ dot v s) →
      dot w (shift (times B i) s) ≤ dot v (shift (times B i) s) := by
  obtain ⟨N,hN⟩ := finite_signed_bound (fun w => dot w s - dot v s)
    (budgetRadius p q + radius v + 2*span p q)
  let B := (N:Int)+1
  refine ⟨B,fun w hw tie => ?_⟩
  rw [dot_shift,dot_shift,dot_times,dot_times]
  by_cases e : dot w i = dot v i
  · have := tie e
    rw [e]; omega
  have := h w hw
  have gap := Int.mul_le_mul_of_nonneg_left (show dot w i + 1 ≤ dot v i by omega)
    (show 0 ≤ B by dsimp [B]; omega)
  rw [Int.mul_add,Int.mul_one] at gap
  have bd := hN w (by
    have := Options.bound u af hw
    unfold Box
    change w.1.natAbs + w.2.natAbs ≤ budgetRadius p q + radius v + 2*span p q at this
    omega)
  dsimp only [B] at gap ⊢
  omega

theorem face_t_ne (f : Face) : f.t ≠ O := by
  intro e
  have h := f.orientation
  simp [e,determinant,O] at h

theorem face_tie (f : Face) (ne : i ≠ O) (tangent : determinant f.t i = 0)
    (tie : dot w i = dot v i) : dot w f.t = dot v f.t := by
  have e := Frame.expand (p:=f.p) (q:=f.q) (t:=f.t) (s:=f.s)
    ⟨f.hp,f.hq,f.orientation⟩ i
  rw [tangent,times_zero,shift_O] at e
  have nz : determinant i f.s ≠ 0 := by
    intro z
    rw [z,times_zero] at e
    exact ne e.symm
  apply Int.eq_of_mul_eq_mul_left nz
  rw [← dot_times,← dot_times,e,tie]

theorem face_increment (f : Face) (hi : Bool) (z : dot w f.t = 0) :
    w = times (orient hi * dot w f.s) (Slope.normal (bandIndex f hi)) := by
  refine (normal_decomp f.orientation z).trans ?_
  rw [bandIndex_normal]
  cases hi <;> simp [orient,times,Int.neg_mul_neg]

theorem Rim.increment (h : Rim f hi v) (zero : f.m = 0) :
    v = times (orient hi * EndRate f hi) (Slope.normal (bandIndex f hi)) := by
  rw [← h.2]
  exact face_increment f hi (h.1.trans zero)

theorem Rim.mate_bound (h : Rim f hi v) (zero : f.m = 0)
    (top : TopRate b f.p f.q (bandIndex f hi) (orient hi * EndRate f hi) 1)
    (phase : BandPhase b f.p f.q v (bandIndex f hi) a)
    (mate : Mate b f.p f.q a w) (tie : dot w f.t = dot v f.t) :
    dot w (times (orient hi) f.s) ≤ dot v (times (orient hi) f.s) := by
  rw [dot_times,dot_times,h.2]
  apply Int.le_of_not_gt
  intro gt
  obtain ⟨l,_,vl,lf,G,aG,lg⟩ := mate
  have af := phase.1
  rw [h.increment zero] at af
  have aw := face_increment f hi (tie.trans (h.1.trans zero))
  rw [aw] at aG
  have rate := aG.rate f.hp f.hq
  have bg := phase.2.propagate f.hp f.hq lf lg vl aG.normal_cyl
    (af.rate f.hp f.hq) rate (by decide) (by decide)
    (Int.le_trans top.1 (Int.le_of_lt gt)) (by simp only [Int.mul_one]; exact gt)
  have bd := top.2.2.2 _ 1 (by decide) ⟨G,bg,rate⟩
  simp only [Int.mul_one] at bd
  exact Int.not_le_of_gt gt bd

end Arena.Point
