import Arena.FiniteChambers

/-! Local maximality of the capped envelope forces uniqueness inside a
finite cut, with equality only on the outside boundary. Both placements
of the cut must avoid the pins. -/

namespace Arena.Finite

open Slope Alt

variable {b a : Field} {xs : List (Site × Nat)} {h g : Signed} {U : Site → Prop}
  {d x n X : Site} {c : Int}

theorem PinnedEnvelope.compare (env : PinnedEnvelope b (sources xs) a h) (hg : Good b g)
    (small : ∃ K : Nat, ∀ x, U x → radius x ≤ K)
    (clear : ∀ x, U x → x ∉ sources xs)
    (edge : ∀ x y, Adj x y → U x → ¬ U y → g y ≤ h y)
    (hx : U x) : g x ≤ h x := by
  classical
  have loc := env.localize.splice hg small (fun z y hz e hy => edge z y e hz hy)
  have cap : Capped (sources xs) a (fun z => if U z then max (h z) (g z) else h z) := by
    intro z hz
    simp only [ite_eq_right (fun k => clear z k hz)]
    exact env.ceiling z hz
  have led := env.major_local loc cap x
  simp only [hx,↓reduceIte] at led
  omega

theorem PinnedEnvelope.cut (env : PinnedEnvelope b (sources xs) a h) (pd : Period b d)
    (small : ∃ K : Nat, ∀ x, U x → radius x ≤ K)
    (clear : ∀ x, U x → x ∉ sources xs ∧ shift x d ∉ sources xs)
    (edge : ∀ x y, Adj x y → U x → ¬ U y → h (shift y d) = h y + c)
    (hx : U x) : h (shift x d) = h x + c := by
  have back (z : Site) : shift (shift z (Point.neg d)) d = z := by
    apply Prod.ext <;> simp only [shift,Point.neg] <;> omega
  have back' (z : Site) : shift (shift z d) (Point.neg d) = z := by
    apply Prod.ext <;> simp only [shift,Point.neg] <;> omega
  have upper : h (shift x d) + -c ≤ h x := by
    refine env.compare ((env.localize.good.move pd).plus (-c)) small
      (fun z hz => (clear z hz).1) ?_ hx
    intro z y e hz hy
    rw [edge z y e hz hy]; omega
  have lower : h (shift (shift x d) (Point.neg d)) + c ≤ h (shift x d) := by
    apply env.compare (U:=fun z => U (shift z (Point.neg d)))
      ((env.localize.good.move pd.minus).plus c)
    · obtain ⟨K,bound⟩ := small
      refine ⟨K + radius d,fun z hz => ?_⟩
      have le := radius_add (shift z (Point.neg d)) d
      rw [back] at le
      exact Nat.le_trans le (Nat.add_le_add_right (bound _ hz) _)
    · intro z hz
      have away := (clear _ hz).2
      rwa [back] at away
    · intro z y e hz hy
      have h := edge _ _ (adj_shift e (Point.neg d)) hz hy
      rw [back] at h
      exact Int.le_of_eq h.symm
    · rwa [back']
  rw [back'] at lower
  omega

def Slab (n X : Site) (W : Nat) (A B : Int) (z : Site) : Prop :=
  (projection n z).natAbs ≤ W ∧ A ≤ projection X z ∧ projection X z ≤ B

theorem Slab.bounded {W : Nat} {A B : Int} (det : determinant n X ≠ 0) :
    ∃ K : Nat, ∀ x, Slab n X W A B x → radius x ≤ K := by
  refine ⟨(radius n + radius X)*(W+A.natAbs+B.natAbs),?_⟩
  rintro x ⟨small,lo,hi⟩
  exact Point.NearBox.radius_bound det ⟨by omega,by omega⟩

theorem Slab.edge {W : Nat} {A B : Int} {y : Site}
    (e : Adj x y) (hx : Slab n X W A B x) (hy : ¬ Slab n X W A B y) :
    (projection n y).natAbs ≤ W + radius n ∧ A - radius X ≤ projection X y ∧
      (Collar n W y ∨ (projection X y-A).natAbs ≤ radius X ∨
        (projection X y-B).natAbs ≤ radius X) := by
  have := projection_step X e
  have := projection_step X e.symm
  have := projection_step n e
  have := projection_step n e.symm
  unfold Slab at hx hy
  unfold Collar
  omega

end Arena.Finite
