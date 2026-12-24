import Arena.FiniteBound
import Arena.TiltTemplate

/-! Scale-covariant oscillation and template bounds. The bound on a
template uses only a bound on the rational slope, even if the common
denominator is not fixed in advance. -/

namespace Arena.Finite.Scaled

open Arena.Slope

variable {b : Field} {p q : Nat} {v x y : Site} {f : Signed}
  {l : Template} {k : Int}

def Defect (f : Signed) (k : Int) : Prop :=
  ∀ x, 4*f x ≤ f (E x) + f (W x) + f (N x) + f (S x) + 3*k

theorem defect (fit : Fits l k f) (hl : Valid b l) (hk : 0 < k) : Defect f k := by
  intro x
  have lo : -3 ≤ l x (E x) + l x (W x) + l x (N x) + l x (S x) := by
    have := hl x
    unfold ValidAt at this
    omega
  have h := Int.mul_le_mul_of_nonneg_left lo (Int.le_of_lt hk)
  simp only [Int.mul_add,Int.mul_neg,Int.mul_comm k 3] at h
  have := fit x _ (.inl rfl)
  have := fit x _ (.inr (.inl rfl))
  have := fit x _ (.inr (.inr (.inl rfl)))
  have := fit x _ (.inr (.inr (.inr rfl)))
  omega

private theorem harmonic_sum (a x : Site) :
    dot a (E x) + dot a (W x) + dot a (N x) + dot a (S x) = 4*dot a x := by
  simp only [dot,E,W,N,S,Int.mul_add,Int.mul_sub,Int.mul_one]
  omega

private theorem corr_at (hf : Defect f k) (p q : Nat) (v x : Site) :
    4*corr p q v f x ≤ corr p q v f (E x) + corr p q v f (W x) +
      corr p q v f (N x) + corr p q v f (S x) + 3*((p:Int)*q*k) := by
  have h := Int.mul_le_mul_of_nonneg_left (hf x)
    (Int.mul_nonneg (Int.natCast_nonneg p) (Int.natCast_nonneg q))
  simp only [Int.mul_add,Int.mul_left_comm ((p:Int)*q) 4,Int.mul_left_comm ((p:Int)*q) 3] at h
  have := harmonic_sum (liftSlope p q v) x
  unfold corr
  omega

private theorem corr_step (hf : Defect f k) (p q : Nat) (v : Site)
    {M : Int} (upper : ∀ z, corr p q v f z ≤ M) (e : Adj x y) :
    M - corr p q v f y ≤ 4*(M - corr p q v f x) + 3*((p:Int)*q*k) := by
  have h := corr_at hf p q v x
  have := upper (E x)
  have := upper (W x)
  have := upper (N x)
  have := upper (S x)
  rcases e with rfl|rfl|rfl|rfl <;> omega

private theorem corr_path (hk : 0 ≤ k) (hf : Defect f k) (p q : Nat) (v : Site)
    (upper : ∀ z, corr p q v f z ≤ corr p q v f x)
    (r : Nat) (d : Site) (hd : radius d ≤ r) :
    corr p q v f x - corr p q v f (shift x d) ≤ (p:Int)*q*k*toll r 0 := by
  induction r generalizing d with
  | zero =>
    unfold radius at hd
    have zero : d = O := by apply Prod.ext <;> simp only [O] <;> omega
    simp [zero,shift_O,toll]
  | succ r ih =>
    by_cases zero : d = O
    · rw [zero,shift_O,Int.sub_self]
      exact Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)) hk)
        (Int.natCast_nonneg _)
    obtain ⟨e,adj,dist⟩ := closer zero
    have step := corr_step hf p q v upper (adj_shift adj.symm x)
    rw [shift_comm e,shift_comm d] at step
    have := ih e (by omega)
    simp only [toll,Int.natCast_add,Int.natCast_mul,Int.cast_ofNat_Int,Int.mul_add]
    rw [Int.mul_left_comm _ 4,Int.mul_comm _ 3]
    omega

/-- Scaled oscillation on all sites, including arbitrary lifts of a class. -/
theorem osc (hk : 0 ≤ k) (hp : 0 < p) (hq : 0 < q) (ha : Affine p q v f)
    (hf : Defect f k) (x y : Site) :
    corr p q v f x - corr p q v f y ≤ (p:Int)*q*k*toll (p+q) 0 := by
  obtain ⟨B,hB⟩ := ha.error hp hq
  have upper (u : Site) : corr p q v f u ≤ B := by
    have := hB u; unfold corr; omega
  obtain ⟨z,_,extreme⟩ := min_at (fun _ : Site => True)
    (fun u => ((B : Int) - corr p q v f u).toNat) O trivial
  have largest (u : Site) : corr p q v f u ≤ corr p q v f z := by
    have := extreme u trivial
    have := upper u; have := upper z; omega
  let d := repOf p q (vec z y)
  let i := cell p q (vec z y)
  have hit : moveBy p q i (shift z d) = y := by
    rw [move_shift,shift_assoc,← move_shift]
    unfold d i
    rw [move_rep hp hq,plus_vec]
  have repEq : repOf p q (shift z d) = repOf p q y :=
    (rep_shift p q (shift z d) i).symm.trans (congrArg (repOf p q) hit)
  have same : corr p q v f (shift z d) = corr p q v f y := by
    unfold corr
    rw [ha.correction hp hq (shift z d),ha.correction hp hq y,repEq]
  have path := corr_path hk hf p q v largest (p+q) d (rep_radius hp hq _)
  rw [same] at path
  have := largest x
  omega


private theorem lift_bound (hp : 0 < p) (hq : 0 < q) (v : Site) :
    (radius (liftSlope p q v) : Int) ≤ (p:Int)*q*radius v := by
  have a : v.1.natAbs*q ≤ p*q*v.1.natAbs := by
    rw [Nat.mul_comm v.1.natAbs]
    exact Nat.mul_le_mul_right _ (by have := Nat.mul_le_mul_right q hp; omega)
  have d : v.2.natAbs*p ≤ p*q*v.2.natAbs := by
    rw [Nat.mul_comm v.2.natAbs]
    exact Nat.mul_le_mul_right _ (by have := Nat.mul_le_mul_left p hq; omega)
  rw [← Int.natCast_mul,← Int.natCast_mul]
  simp only [radius,liftSlope,Int.natAbs_mul,Int.natAbs_natCast,Nat.mul_add]
  omega

theorem step_bound {D : Nat} (hp : 0 < p) (hq : 0 < q) (hk : 0 < k)
    (ha : Affine p q v f) (hf : Defect f k) (hv : (radius v : Int) ≤ k*D) (e : Adj x y) :
    f y - f x ≤ k*(toll (p+q) 0 + D : Nat) := by
  have pq : 0 < (p:Int)*q := Int.mul_pos (by omega) (by omega)
  have osc := osc (Int.le_of_lt hk) hp hq ha hf y x
  have dotB : dot (liftSlope p q v) y - dot (liftSlope p q v) x ≤
      (p:Int)*q * radius v := by
    have h := projection_step (liftSlope p q v) e
    unfold projection at h
    unfold dot
    have := lift_bound hp hq v
    omega
  have := Int.mul_le_mul_of_nonneg_left hv (Int.le_of_lt pq)
  apply Int.le_of_mul_le_mul_left _ pq
  unfold corr at osc
  simp only [Int.natCast_add,Int.mul_sub,Int.mul_add,← Int.mul_assoc] at this ⊢
  omega

def limit (p q D : Nat) : Nat := 3 + 3 * (toll (p+q) 0 + D)

theorem symbol_bound {D : Nat} (hp : 0 < p) (hq : 0 < q) (hk : 0 < k)
    (ha : Affine p q v f) (hf : Defect f k) (hv : (radius v : Int) ≤ k*D)
    (fit : Fits l k f) (hl : ValidAt b l x) (e : Adj x y) :
    (l x y).natAbs ≤ limit p q D := by
  have upper (z : Site) (a : Adj x z) : l x z ≤ (toll (p+q) 0 + D : Nat) :=
    Int.le_of_mul_le_mul_left (Int.le_trans (fit _ _ a) (step_bound hp hq hk ha hf hv a)) hk
  have := upper _ (.inl rfl)
  have := upper _ (.inr (.inl rfl))
  have := upper _ (.inr (.inr (.inl rfl)))
  have := upper _ (.inr (.inr (.inr rfl)))
  unfold ValidAt at hl
  unfold limit
  rcases e with rfl|rfl|rfl|rfl <;> omega

end Arena.Finite.Scaled
