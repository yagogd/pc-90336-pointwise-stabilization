import Arena.TiltCylinder

/-! Side cuts at both ends of a band. The two alternatives never have to be
decided by the machine. Their disjunction is used inside a proof by contradiction. -/
namespace Arena.Slope

variable {b : Field} {d : Signed} {D B : Nat} {t a : Site}

def EndCuts (b : Field) (d : Signed) (a t : Site) (M : Nat) : Prop :=
  ∀ h, Held b h → (∀ x, 0 ≤ h x) → ∀ R K : Nat, ∃ n : Nat, K ≤ n ∧
    ∀ x, radius x ≤ R → h (shift x (times n t)) + dot a x ≤ d (shift x (times n t)) + M

theorem end_cuts (hd : Cap b d) (grad : GradientBound b D) (per : Period b t)
    (perp : dot a t = 0) (rise : CylRise b a t B)
    {C : Int} (high : ∀ x, 2 * dot a x ≤ d x + C) :
    ∃ M, EndCuts b d a t M := by
  by_cases tail : ∃ K : Nat, ∃ A : Int, ∀ n : Nat, K ≤ n → d (times n t) ≤ A
  · obtain ⟨K,A,H⟩ := tail
    refine ⟨B+A.natAbs+C.natAbs,fun h hh lo R k => ?_⟩
    obtain ⟨L,hL⟩ := hh.1.2
    obtain ⟨g,tr⟩ := trace_exists lo hL t
    have low : g O ≤ A := by
      apply tr.upper
      refine ⟨K,fun n hn => ?_⟩
      rw [O_shift]
      exact Int.le_trans (hd.top _ hh _) (H n hn)
    obtain ⟨n,hn⟩ := tr.on_ball R
    refine ⟨max k n,Nat.le_max_left ..,fun x hx => ?_⟩
    have le := hn (max k n) (Nat.le_max_right ..) x hx
    by_cases plus : 0 ≤ dot a x
    · have h1 := rise _ (tr.physical per hh.1) tr.period x plus
      have h2 := high (shift x (times (max k n : Nat) t))
      rw [dot_shift,dot_times,perp,Int.mul_zero,Int.add_zero] at h2
      omega
    · have h1 := hd.top _ hh (shift x (times (max k n : Nat) t))
      omega
  · refine ⟨0,fun h hh _ R k => ?_⟩
    obtain ⟨A,hA⟩ := hh.1.2
    have unbounded (L : Int) : ∃ n : Nat, k ≤ n ∧ L < d (times n t) := by
      apply Classical.byContradiction
      intro none
      exact tail ⟨k,L,fun n hn => Int.le_of_not_gt (fun e => none ⟨n,hn,e⟩)⟩
    obtain ⟨n,hn,e⟩ := unbounded (A + ((radius a*R : Nat):Int) + ((D*R : Nat):Int))
    refine ⟨n,hn,fun x hx => ?_⟩
    have h1 := hA (shift x (times n t))
    have h2 := dot_bound a x hx
    have h3 := (hd.local.slope grad).close (shift x (times n t)) (times n t)
    have h4 : radius (vec (shift x (times n t)) (times n t)) = radius x := by
      simp only [radius,vec,shift]; omega
    rw [h4] at h3
    have := Nat.mul_le_mul_left D hx; omega

theorem both_ends (hd : Cap b d) (grad : GradientBound b D) (s : Strip b a t)
    (hb : Stable b) {C : Int} (high : ∀ x, 2 * dot a x ≤ d x + C) :
    ∃ M N, EndCuts b d a t M ∧ EndCuts b d a (-t.1,-t.2) N := by
  obtain ⟨B,hB⟩ := cylinder_slope_one hb s (cyl_gradient grad _)
  have hn : CylRise b a (-t.1,-t.2) B := by
    intro f hf hc
    exact hB f hf (by simpa using hc.neg)
  have perp : dot a (-t.1,-t.2) = 0 := by
    have := s.transverse
    simp only [dot,Int.mul_neg] at this ⊢
    omega
  obtain ⟨M,hM⟩ := end_cuts hd grad s.periodic s.transverse hB high
  obtain ⟨N,hN⟩ := end_cuts hd grad s.periodic.minus perp hn high
  exact ⟨M,N,hM,hN⟩

end Arena.Slope
