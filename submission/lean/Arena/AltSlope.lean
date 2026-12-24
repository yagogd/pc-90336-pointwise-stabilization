import Arena.AltPartition

/-! Discrete uniformization of the family of positive responses. A scalar
slope either stays far enough from every possible short zero, or it can
use the strategy at a nearby exact rational zero. This removes any use
of real compactness or a supplied quantitative drift assumption. -/
namespace Arena.Alt

variable {I E : Type} {g : Game I E} {d : I → E → Site}
    {R : I → E → Prop} {A : I → Prop}

theorem Game.step_bound (g : Game I E) (d : I → E → Site) :
    ∃ C : Nat, ∀ i e, radius (d i e) ≤ C := by
  have ex (i : I) := finiteBound g.edges (fun e => radius (d i e))
  obtain ⟨f,h⟩ := Classical.axiomOfChoice ex
  obtain ⟨C,hC⟩ := finiteBound g.states f
  exact ⟨C, fun i e => Nat.le_trans (h i _ (g.edge_mem e)) (hC i (g.state_mem i))⟩

def Game.Short (g : Game I E) (d : I → E → Site) (R : I → E → Prop) (w : Site) :=
  ∃ i n, 0 < n ∧ n ≤ g.states.length ∧ g.Walk d R i i n w

def Game.Enough (g : Game I E) (d : I → E → Site) (R : I → E → Prop)
    (D K k : Int) :=
  ∀ w, g.Short d R w → K ≤ D * projection (K,k) w

theorem Game.short_bound {C : Nat} (hC : ∀ i e, radius (d i e) ≤ C)
    {w : Site} (h : g.Short d R w) : radius w ≤ g.states.length * C := by
  obtain ⟨i,n,_,hn,h⟩ := h
  exact Nat.le_trans (h.radius hC) (Nat.mul_le_mul_right _ hn)

private def CloseZero (B D K k : Int) : Prop :=
  ∃ u v : Int, 0 < v ∧ v ≤ B ∧ -K < D*(k*v-K*u) ∧ D*(k*v-K*u) < K

private theorem close_bound {B D K k u v : Int} {w : Site} (hK : 0 < K)
    (hD : 2*B < D)
    (hv : 0 < v) (hvB : v ≤ B) (hy : -B ≤ w.2 ∧ w.2 ≤ B)
    (h₁ : -K < D * (k*v-K*u)) (h₂ : D * (k*v-K*u) < K)
    (pos : 0 < projection (v,u) w) : K ≤ D * projection (K,k) w := by
  let err := D * (k*v-K*u)
  have lower : -(B*K) ≤ w.2*err := by
    by_cases nonneg : 0 ≤ w.2
    · have h := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt h₁) nonneg
      have h' := Int.mul_le_mul_of_nonneg_right hy.2 (Int.le_of_lt hK)
      rw [Int.mul_neg] at h
      unfold err; omega
    · have h := Int.mul_le_mul_of_nonpos_left (by omega : w.2 ≤ 0) (Int.le_of_lt h₂)
      have h' := Int.mul_le_mul_of_nonneg_right hy.1 (Int.le_of_lt hK)
      rw [Int.neg_mul] at h'
      unfold err; omega
  have id : v*(D * projection (K,k) w) = D*K*projection (v,u) w + w.2*err := by
    simp only [projection, err]
    grind
  have pos' : 1 ≤ projection (v,u) w := by omega
  have hp := Int.mul_le_mul_of_nonneg_left pos' (Int.mul_nonneg (by omega : 0 ≤ D) (Int.le_of_lt hK))
  rw [Int.mul_one] at hp
  have hd := Int.mul_lt_mul_of_pos_right hD hK
  rw [Int.mul_assoc] at hd
  have hv' := Int.mul_le_mul_of_nonneg_right hvB (Int.le_of_lt hK)
  apply Int.le_of_mul_le_mul_left _ hv
  omega

private theorem away_bound {B D K k : Int} {w : Site}
    (hK : 0 < K) (hD : 0 < D) (away : ¬CloseZero B D K k)
    (hy : -B ≤ w.2 ∧ w.2 ≤ B) (pos : 0 < projection (K,k) w) :
    K ≤ D * projection (K,k) w := by
  apply Int.le_of_not_gt
  intro small
  have gain : 0 < D * projection (K,k) w := Int.mul_pos hD pos
  rcases Int.lt_trichotomy w.2 0 with neg | zero | plus
  · apply away
    refine ⟨w.1,-w.2,by omega,by omega,?_⟩
    rw [show D*(k*(-w.2)-K*w.1) = -(D*projection (K,k) w) by unfold projection; grind]
    omega
  · simp only [projection, zero, Int.mul_zero, Int.add_zero] at pos small
    have := Int.mul_le_mul_of_nonneg_right (by omega : 1 ≤ D) (Int.le_of_lt pos)
    rw [Int.one_mul] at this
    have hx : 0 < w.1 :=
      Int.lt_of_mul_lt_mul_left (by rw [Int.mul_zero]; exact pos) (Int.le_of_lt hK)
    have h := Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ w.1) (Int.le_of_lt hK)
    rw [Int.mul_one] at h
    omega
  · apply away
    refine ⟨-w.1,w.2,plus,hy.2,?_⟩
    rw [show D*(k*w.2-K*(-w.1)) = D*projection (K,k) w by unfold projection; grind]
    omega

theorem Game.uniform_slope {C : Nat} (hC : ∀ i e, radius (d i e) ≤ C)
    (can : ∀ q : Site, 0 < q.1 → ∃ R, g.Response A R ∧ g.Positive d q R)
    {D K : Int} (hD : 2*(↑(g.states.length * C) : Int) < D) (hK : 0 < K)
    (k : Int) : ∃ R, g.Response A R ∧ g.Enough d R D K k := by
  let B : Int := g.states.length * C
  have box {R : I → E → Prop} {w : Site} (h : g.Short d R w) :
      -B ≤ w.2 ∧ w.2 ≤ B := by
    have := Game.short_bound hC h
    unfold B
    unfold radius at this
    omega
  by_cases near : CloseZero B D K k
  · obtain ⟨u,v,hv,hvB,h₁,h₂⟩ := near
    obtain ⟨R,hr,p⟩ := can (v,u) hv
    refine ⟨R,hr,fun w h => ?_⟩
    have hy := box h
    obtain ⟨_,_,hn,_,path⟩ := h
    exact close_bound hK hD hv hvB hy h₁ h₂ (p hn path)
  obtain ⟨R,hr,p⟩ := can (K,k) hK
  refine ⟨R,hr,fun w h => ?_⟩
  have hy := box h
  obtain ⟨_,_,hn,_,path⟩ := h
  exact away_bound hK (by omega) near hy (p hn path)

theorem endpoints {M B : Int} {w : Site} (nonneg : 0 ≤ B) (big : B < M)
    (hx : w.1 ≤ B) (pos : 0 < projection (1,-M) w) : w.2 ≤ 0 := by
  apply Int.le_of_not_gt
  intro hy
  have : 0 < M := by omega
  have h := Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ w.2) (Int.le_of_lt this)
  simp only [projection,Int.one_mul,Int.neg_mul] at pos
  rw [Int.mul_one] at h
  omega

end Arena.Alt
