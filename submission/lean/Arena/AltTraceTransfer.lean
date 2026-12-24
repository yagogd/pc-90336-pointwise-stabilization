import Arena.AltTraceAtlas
import Arena.FinitePins

/-! A finite improvement of the limit would improve the capped
obstacle solution far from every pin. -/
namespace Arena.Alt.Trace
open Arena.Point Arena.Slope

variable {b a : Field} {xs : List (Site × Nat)} {h g c : Signed} {d X : Site}

structure Maximal (b : Field) (xs : List (Site × Nat)) (a : Field) (c h : Signed) : Prop where
  good : Good b h
  pin : Finite.Capped (Finite.sources xs) a h
  below : ∀ x, h x ≤ c x
  fixed : ∀ v, Good b v → Finite.Capped (Finite.sources xs) a v →
    (∀ x, v x ≤ c x) → ∀ x, v x ≤ h x

theorem Maximal.transfer (hh : Maximal b xs a c h) (ag : Along h g d)
    (per : Period b d) (cap : Cyl d c) (pos : 0 < projection X d) : Rigid b c g := by
  classical
  have t := ag.trace
  have cg (x : Site) : g x ≤ c x := t.upper ⟨0,fun j _ => by
    have := hh.below (shift x (times j d)); rwa [cap.multiple] at this⟩
  refine ⟨t.good per hh.good,cg,?_⟩
  rintro v hv cv ⟨n,eq⟩ x
  by_cases small : n < radius x
  · exact Int.le_of_eq (eq x small)
  obtain ⟨k,hk⟩ := ag.ball (n+1)
  obtain ⟨l,hl⟩ := far pos O ((radius X * (Finite.sourceRadius xs+n) : Nat) + 1)
  let r := times (k+l : Nat) d
  have p : Period b r := period_multiple per _
  have cycle : Cyl r c := cap.multiple _
  have big : Finite.sourceRadius xs+n < radius r := by
    apply Nat.lt_of_not_ge
    intro bound
    have cost := Nat.le_trans (dot_radius X r) (Nat.mul_le_mul_left _ bound)
    have hit := hl (k+l) (by omega)
    rw [O_shift] at hit
    change (projection X r).natAbs ≤ _ at cost
    change _ ≤ projection X r at hit
    omega
  have agree (y : Site) (hy : radius y ≤ n+1) : h (shift y r) = g y := hk (k+l) (by omega) y hy
  let U (y : Site) := radius (shift y (neg r)) ≤ n
  let w (y : Site) := if U y then max (h y) (v (shift y (neg r))) else h y
  have pin (z : Site) (hz : z ∈ Finite.sources xs) : ¬ U z := by
    intro e
    have aux := radius_add (shift z (neg r)) (neg z)
    have shape : shift (shift z (neg r)) (neg z) = neg r := by
      apply Prod.ext <;> simp only [shift,neg] <;> omega
    rw [shape,show radius (neg r) = radius r by simp [radius,neg],
      show radius (neg z) = radius z by simp [radius,neg]] at aux
    have := Finite.sources_bound hz
    unfold U at e
    omega
  have good : Good b w := hh.good.splice (U:=U) (hv.move p.minus) (by
    intro i j hi e hj
    change v (shift j (neg r)) ≤ h j
    have ed := radius_adj (adj_shift e (neg r))
    unfold U at hi hj
    rw [eq _ (by omega),← agree _ (by omega),undo]; omega)
  have max' := hh.fixed w good (by
    intro y hy; simp only [w,pin y hy,↓reduceIte]; exact hh.pin _ hy) (by
    intro y
    have a := cv (shift y (neg r))
    rw [show c (shift y (neg r)) = c y from cycle.neg _] at a
    have := hh.below y
    unfold w; split <;> omega) (shift x r)
  have ux : U (shift x r) := by unfold U; rw [redo]; omega
  simp only [w,ux,↓reduceIte,redo,agree _ (show radius x ≤ n+1 by omega)] at max'
  omega

end Arena.Alt.Trace
