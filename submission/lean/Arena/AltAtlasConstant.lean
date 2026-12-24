import Arena.AltAtlasBarrier
import Arena.PointOrigin
import Arena.Pins

/-! No decomposition into binary waves is needed. A connected component
strictly above any level must reach a pin above that level, by truncating
only that component. A cofinal minimum blocks such paths. -/
namespace Arena.Alt
open Arena.Point

variable {b g u : Field} {X Y x y z s t : Site} {K k p q : Nat} {S : List Site}

theorem superlevel_path (hb : Stable b) (hu : LeastMajorant b g u) (high : k < u x) :
    ∃ t, k < g t ∧ Reach (fun y => k < u y) x t := by
  classical
  apply Classical.byContradiction
  intro none
  let R := Reach (fun y => k < u y) x
  let w (y : Site) := if R y then k else u y
  have cmp (y : Site) : w y ≤ u y := by
    unfold w
    split
    next h => exact Nat.le_of_lt h.finish
    next => exact Nat.le_refl _
  have small (y : Site) (h : R y) : g y ≤ k := Nat.le_of_not_gt (fun e => none ⟨y,e,h⟩)
  have stab : Stabilizer b w := by
    intro y
    by_cases h : R y
    · have low (z : Site) (e : Adj y z) : w z ≤ k := by
        unfold w
        split
        · exact Nat.le_refl _
        next no => exact Nat.le_of_not_gt (fun f => no (h.step e f))
      have := low (E y) (.inl rfl)
      have := low (W y) (.inr (.inl rfl))
      have := low (N y) (.inr (.inr (.inl rfl)))
      have := low (S y) (.inr (.inr (.inr rfl)))
      have := hb y
      rw [show w y = k by simp [w,h],incoming]
      omega
    · have := incoming_mono cmp y
      have := hu.1.1 y
      rw [show w y = u y by simp [w,h]]
      omega
  have lower (y : Site) : g y ≤ w y := by
    unfold w
    split
    next h => exact small _ h
    next => exact hu.1.2 y
  have := hu.2 w ⟨stab,lower⟩ x
  rw [show w x = k by exact ite_eq_left (show R x from .base high)] at this
  omega

theorem deep_minimum (det : determinant X Y ≠ 0) (bound : ∀ x, u x ≤ K) :
    ∃ (k : Nat) (r : Int), Deep (fun x => u x = k) X Y ∧
      ∀ x, r ≤ projection X x → r ≤ projection Y x → k ≤ u x := by
  have all : Deep (fun x => u x ≤ K) X Y := by
    obtain ⟨w,eq,pos⟩ := diagonal det
    intro M
    have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ projection X w by omega)
      (show 0 ≤ max M 0 by omega)
    rw [Int.mul_one] at this
    exact ⟨sc (max M 0) w,bound _,by rw [projection_sc]; omega,
      by rw [projection_sc,← eq]; omega⟩
  obtain ⟨k,co,minimal⟩ := min_at (fun k => Deep (fun x => u x ≤ k) X Y) id K all
  have lower : ∃ r : Int, ∀ x, r ≤ projection X x → r ≤ projection Y x → k ≤ u x := by
    apply Classical.byContradiction
    intro no
    have bad (r : Int) : ∃ x, u x < k ∧ r ≤ projection X x ∧ r ≤ projection Y x := by
      apply Classical.byContradiction
      intro none
      exact no ⟨r,fun x a d => Nat.le_of_not_gt (fun e => none ⟨x,e,a,d⟩)⟩
    have co' : Deep (fun x => u x ≤ k-1) X Y := by
      intro M
      obtain ⟨x,h,a,d⟩ := bad M
      exact ⟨x,by omega,a,d⟩
    have le : k ≤ k-1 := minimal _ co'
    obtain ⟨x,h,_⟩ := bad 0
    omega
  obtain ⟨r,lo⟩ := lower
  refine ⟨k,r,?_,lo⟩
  intro M
  obtain ⟨x,h,a,d⟩ := co (max M r)
  exact ⟨x,Nat.le_antisymm h (lo x (by omega) (by omega)),by omega,by omega⟩

theorem minimum_quota (hu : Stabilizer b u) (eq : u x = k)
    (low : ∀ z, Adj x z → k ≤ u z) : Point.Quota b (fun y => u y = k) x := by
  have cmp (z : Site) (e : Adj x z) : k + Point.off (fun y => u y = k) z ≤ u z := by
    have := low z e
    unfold Point.off
    split <;> omega
  have := cmp (E x) (.inl rfl)
  have := cmp (W x) (.inr (.inl rfl))
  have := cmp (N x) (.inr (.inr (.inl rfl)))
  have := cmp (S x) (.inr (.inr (.inr rfl)))
  have := hu x
  unfold Point.Quota
  simp only [incoming] at *
  omega

theorem constant_in (hp : 0 < p) (hq : 0 < q) (per : Axial b p q) (hb : Stable b)
    (rec' : Recurrent b) (hu : LeastMajorant b g u) (bound : ∀ x, u x ≤ K)
    (support : ∀ x, g x ≠ 0 → x ∈ S)
    (det : determinant X Y ≠ 0) (weak : WeakCone b X Y) :
    ∃ D k : Nat, ∀ x, D ≤ projection X x → D ≤ projection Y x → u x = k := by
  have phase : PhaseData b b p q (fun _ => 0) := ⟨hp,hq,hb,per,by simp [Slope.res]⟩
  have strong := weak.strong det phase rec'
  obtain ⟨k,l,deep,floor⟩ := deep_minimum det bound
  obtain ⟨B,hB⟩ := bound_list (fun x => (projection X x).natAbs) S
  let r := max l ((B:Int)+1)
  have quota : InnerQuota b (fun x => u x = k) X Y r := by
    intro x hit a d
    apply minimum_quota hu.1.1 hit
    intro z e
    have := projection_step X e.symm
    have := projection_step Y e.symm
    apply floor <;> unfold r at * <;> omega
  obtain ⟨U,stay⟩ := trap_path (strong.horizontal hp hq hb per det)
    (strong.symm.horizontal hp hq hb per (det_swap det)) det quota deep
    (Q := fun x => k < u x) (by intro x e h; omega)
  refine ⟨(max U l).toNat,k,?_⟩
  intro x a d
  apply Nat.le_antisymm _ (floor x (by omega) (by omega))
  apply Nat.le_of_not_gt
  intro high
  obtain ⟨t,gt,path⟩ := superlevel_path hb hu high
  have := (stay x t (by omega) (by omega) path).1
  have := hB t (support t (by omega))
  unfold r at *
  omega

#print axioms constant_in

end Arena.Alt
