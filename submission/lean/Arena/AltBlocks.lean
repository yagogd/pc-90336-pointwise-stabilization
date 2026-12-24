import Arena.AltSlope

/-! Block estimates valid at every tilt in an interval, including exactly
vertical excursions at the two endpoint strategies. -/
namespace Arena.Alt
variable {I E : Type} {g : Game I E} {d : I → E → Site}
    {R : I → E → Prop} {A : I → Prop} {C : Nat}
    {i j : I} {w : Site} {n : Nat} {D K M k : Int}

/-- The minimum gain can change with the denominator but the block length
does not. -/
def loss (B D M : Nat) := D * (M+1) * B + 1
def Game.block (g : Game I E) (C D M : Nat) :=
  g.scale * (loss (g.states.length * C) D M + 1)

private theorem absProduct {u v s t : Int} (hs : 0 ≤ s)
    (hu : -s ≤ u ∧ u ≤ s) (hv : -t ≤ v ∧ v ≤ t) :
    -(s*t) ≤ u*v := by
  by_cases pos : 0 ≤ v
  · have := Int.mul_le_mul_of_nonneg_right hu.1 pos
    have := Int.mul_le_mul_of_nonneg_left hv.2 hs
    rw [Int.neg_mul] at *
    omega
  have h := Int.mul_le_mul_of_nonpos_right hu.2 (by omega : v ≤ 0)
  have h' := Int.mul_le_mul_of_nonneg_left hv.1 hs
  rw [Int.mul_neg] at h'
  omega

private theorem remainder {B D M : Nat} {w : Site} (hK : 0 < K)
    (hk : -(K*M) ≤ k ∧ k ≤ K*M) (hw : radius w ≤ B) :
    K ≤ (D : Int)*projection (K,k) w + K * loss B D M := by
  have h₁ := Int.mul_le_mul_of_nonneg_left (show -(B:Int) ≤ w.1 by unfold Arena.radius at hw; omega)
    (Int.le_of_lt hK)
  rw [Int.mul_neg] at h₁
  have h₂ := absProduct (Int.mul_nonneg (Int.le_of_lt hK) (Int.natCast_nonneg _))
    hk (show -(B:Int) ≤ w.2 ∧ w.2 ≤ B by unfold Arena.radius at hw; omega)
  have h₃ := Int.mul_le_mul_of_nonneg_left
    (show -(K*B) + -((K*M)*B) ≤ projection (K,k) w by simp only [projection]; omega)
    (Int.natCast_nonneg D)
  have eq : K * loss B D M = K - (D:Int)* (-(K*B) + -((K*M)*B)) := by
    simp only [loss, Int.natCast_add, Int.natCast_mul, Int.natCast_one]
    grind
  omega

theorem Game.Walk.blockEstimate {D M : Nat}
    (path : g.Walk d R i j n w) (hC : ∀ i e, Arena.radius (d i e) ≤ C)
    (hK : 0 < K) (hk : -(K*M) ≤ k ∧ k ≤ K*M)
    (gain : g.Enough d R D K k) :
    (n : Int)*K ≤ (g.scale : Int) *
      ((D:Int)*projection (K,k) w + K * loss (g.states.length*C) D M) := by
  induction n using Nat.strongRecOn generalizing i j w with
  | ind n ih =>
    by_cases long : g.states.length ≤ n
    · obtain ⟨l,r,u,v,hr,hr',eq,loop,p⟩ := path.erase long
      have h := ih (n-r) (by omega) p
      have low := gain u ⟨l,r,hr,hr',loop⟩
      have hrn : r ≤ n := by omega
      have hrB : (r : Int) ≤ g.scale := by unfold scale; omega
      have g₁ := Int.mul_le_mul_of_nonneg_right hrB (Int.le_of_lt hK)
      have g₂ := Int.mul_le_mul_of_nonneg_left low (Int.natCast_nonneg g.scale)
      rw [Int.natCast_sub hrn,Int.sub_mul] at h
      rw [eq,projection_shift,Int.mul_add (D:Int),Int.add_assoc,Int.mul_add (g.scale:Int)]
      omega
    · have hsize := Nat.le_trans (path.radius hC) (Nat.mul_le_mul_right C (by omega : n ≤ g.states.length))
      have h₁ := Int.mul_le_mul_of_nonneg_left (remainder (D:=D) hK hk hsize) (Int.natCast_nonneg g.scale)
      exact Int.le_trans (Int.mul_le_mul_of_nonneg_right
        (by unfold scale; omega : (n : Int) ≤ g.scale) (Int.le_of_lt hK)) h₁

theorem Game.Walk.blockGain {D M : Nat}
    (path : g.Walk d R i j (g.block C D M) w) (hC : ∀ i e, Arena.radius (d i e) ≤ C)
    (hK : 0 < K) (hk : -(K*M) ≤ k ∧ k ≤ K*M)
    (gain : g.Enough d R D K k) :
    K ≤ (D : Int)*projection (K,k) w := by
  have hi := path.blockEstimate hC hK hk gain
  rw [block,Int.natCast_mul,Int.natCast_add,Int.natCast_one,Int.mul_assoc] at hi
  have pos : 0 < (g.scale:Int) := by simp [scale]
  have low := Int.le_of_mul_le_mul_left hi pos
  rw [Int.add_mul,Int.one_mul,Int.mul_comm _ K] at low
  omega

theorem Game.Positive.enough (pos : g.Positive d (1,M) R) (hD : 0 < D) (hK : 0 < K) :
    g.Enough d R D K (K*M) := by
  rintro w ⟨i,n,hn,_,path⟩
  have a : 1 ≤ projection (1,M) w := pos hn path
  have b := Int.mul_le_mul_of_nonneg_left a (Int.le_of_lt hK)
  rw [Int.mul_one] at b
  have eq : projection (K,K*M) w = K * projection (1,M) w := by
    simp only [projection,Int.one_mul,Int.mul_add,Int.mul_assoc]
  rw [eq]
  have := Int.mul_le_mul_of_nonneg_right (by omega : 1 ≤ D)
    (by omega : 0 ≤ K * projection (1,M) w)
  rw [Int.one_mul] at this
  omega

/-- All prefixes have controlled displacement towards the outside of the strip. -/
theorem Game.Walk.upper (path : g.Walk d R i j n w) (hC : ∀ i e, Arena.radius (d i e) ≤ C)
    (big : (↑(g.states.length * C) : Int) < M) (pos : g.Positive d (1,-M) R) :
    w.2 ≤ ↑(g.states.length * C) := by
  induction n using Nat.strongRecOn generalizing i j w with
  | ind n ih =>
    by_cases long : g.states.length ≤ n
    · obtain ⟨l,r,u,v,hr,hr',eq,loop,p⟩ := path.erase long
      have h := ih (n-r) (by omega) p
      have hu := Game.short_bound hC (show g.Short d R u from ⟨l,r,hr,hr',loop⟩)
      have low := endpoints (Int.natCast_nonneg _) big
        (by unfold Arena.radius at hu; omega : u.1 ≤ ↑(g.states.length * C)) (pos hr loop)
      rw [eq]
      simp only [shift]; omega
    · have h := Nat.le_trans (path.radius hC) (Nat.mul_le_mul_right C (by omega : n ≤ g.states.length))
      unfold Arena.radius at h; omega

theorem Game.Walk.lower (path : g.Walk d R i j n w) (hC : ∀ i e, Arena.radius (d i e) ≤ C)
    (big : (↑(g.states.length * C) : Int) < M) (pos : g.Positive d (1,M) R) :
    -(↑(g.states.length * C) : Int) ≤ w.2 := by
  induction n using Nat.strongRecOn generalizing i j w with
  | ind n ih =>
    by_cases long : g.states.length ≤ n
    · obtain ⟨l,r,u,v,hr,hr',eq,loop,p⟩ := path.erase long
      have h := ih (n-r) (by omega) p
      have hu := Game.short_bound hC (show g.Short d R u from ⟨l,r,hr,hr',loop⟩)
      have proj : 0 < projection (1,-M) (u.1,-u.2) := by
        simpa only [projection,Int.neg_mul_neg] using pos hr loop
      have low := endpoints (w:=(u.1,-u.2)) (Int.natCast_nonneg _) big
        (by unfold Arena.radius at hu; omega : u.1 ≤ ↑(g.states.length * C)) proj
      rw [eq]
      simp only [shift] at *; omega
    · have h := Nat.le_trans (path.radius hC) (Nat.mul_le_mul_right C (by omega : n ≤ g.states.length))
      unfold Arena.radius at h; omega

end Arena.Alt
