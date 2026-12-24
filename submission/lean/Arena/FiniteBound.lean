import Arena.TiltAffine

/-! A finite bound on every normalized affine profile, independent of
physical gradient bounds. Multiplication by the index clears denominators;
subtracting the harmonic linear part leaves a periodic correction. -/

namespace Arena.Finite

open Arena.Slope

variable {b : Field} {p q : Nat} {v x y : Site} {f : Signed}

def corr (p q : Nat) (v : Site) (f : Signed) (x : Site) :=
  (p:Int)*q*f x - dot (liftSlope p q v) x

private theorem harmonic_sum (a x : Site) :
    dot a (E x) + dot a (W x) + dot a (N x) + dot a (S x) = 4*dot a x := by
  simp only [dot,E,W,N,S,Int.mul_add,Int.mul_sub,Int.mul_one]
  omega

private theorem corr_at (hf : Good b f) (p q : Nat) (v x : Site) :
    4*corr p q v f x ≤ corr p q v f (E x) + corr p q v f (W x) +
      corr p q v f (N x) + corr p q v f (S x) + 3*((p:Int)*q) := by
  have raw : 4*f x ≤ f (E x) + f (W x) + f (N x) + f (S x) + 3 := by
    have := hf x; unfold At at this; omega
  have h := Int.mul_le_mul_of_nonneg_left raw
    (Int.mul_nonneg (Int.natCast_nonneg p) (Int.natCast_nonneg q))
  rw [Int.mul_left_comm _ 4,Int.mul_add,Int.mul_comm _ 3,Int.mul_add,Int.mul_add,Int.mul_add] at h
  have := harmonic_sum (liftSlope p q v) x
  unfold corr
  omega

private theorem corr_step (hf : Good b f) (p q : Nat) (v : Site)
    {M : Int} (upper : ∀ z, corr p q v f z ≤ M) (e : Adj x y) :
    M - corr p q v f y ≤ 4*(M - corr p q v f x) + 3*((p:Int)*q) := by
  have h := corr_at hf p q v x
  have := upper (E x)
  have := upper (W x)
  have := upper (N x)
  have := upper (S x)
  rcases e with rfl|rfl|rfl|rfl <;> omega

private theorem corr_path (hf : Good b f) (p q : Nat) (v : Site)
    (upper : ∀ z, corr p q v f z ≤ corr p q v f x)
    (r : Nat) (d : Site) (hd : radius d ≤ r) :
    corr p q v f x - corr p q v f (shift x d) ≤ (p:Int)*q*toll r 0 := by
  induction r generalizing d with
  | zero =>
    unfold radius at hd
    have zero : d = O := by apply Prod.ext <;> simp only [O] <;> omega
    simp [zero,shift_O,toll]
  | succ r ih =>
    by_cases zero : d = O
    · rw [zero,shift_O,Int.sub_self]
      exact Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
        (Int.natCast_nonneg _)
    obtain ⟨e,adj,dist⟩ := closer zero
    have step := corr_step hf p q v upper (adj_shift adj.symm x)
    rw [shift_comm e,shift_comm d] at step
    have := ih e (by omega)
    simp only [toll,Int.natCast_add,Int.natCast_mul,Int.cast_ofNat_Int,Int.mul_add]
    rw [Int.mul_left_comm _ 4,Int.mul_comm _ 3]
    omega

/-- Scaled oscillation on all sites, including arbitrary lifts of a class. -/
theorem corr_osc (hp : 0 < p) (hq : 0 < q) (ha : Affine p q v f)
    (hf : Good b f) (x y : Site) :
    corr p q v f x - corr p q v f y ≤ (p:Int)*q*toll (p+q) 0 := by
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
  have path := corr_path hf p q v largest (p+q) d (rep_radius hp hq _)
  rw [same] at path
  have := largest x
  omega

private theorem product_bound (v : Int) {i : Int} {p : Nat} (hi : i.natAbs ≤ p) :
    -(p:Int)*v.natAbs ≤ v*i ∧ v*i ≤ (p:Int)*v.natAbs := by
  have a : (v*i).natAbs ≤ p*v.natAbs := by
    rw [Int.natAbs_mul,Nat.mul_comm p]
    exact Nat.mul_le_mul_left _ hi
  have b : ((v*i).natAbs : Int) ≤ (p:Int)*v.natAbs := by
    rw [← Int.natCast_mul]; omega
  rw [Int.neg_mul]
  omega

private theorem dot_class (v : Site) (x : Site) (hx : x ∈ residuesBox p q) :
    -((p:Int)*q * radius v) ≤ dot (liftSlope p q v) x ∧
      dot (liftSlope p q v) x ≤ (p:Int)*q * radius v := by
  obtain ⟨i,hi,j,hj,rfl⟩ : ∃ i : Nat, i < p ∧ ∃ j : Nat, j < q ∧ (↑i,↑j) = x := by
    simpa only [residuesBox,List.mem_flatMap,List.mem_range,List.mem_map] using hx
  have u := product_bound v.1 (i := (i : Int)) (p := p) (by omega)
  have w := product_bound v.2 (i := (j : Int)) (p := q) (by omega)
  have u1 := Int.mul_le_mul_of_nonneg_left u.1 (Int.natCast_nonneg q)
  have u2 := Int.mul_le_mul_of_nonneg_left u.2 (Int.natCast_nonneg q)
  have w1 := Int.mul_le_mul_of_nonneg_left w.1 (Int.natCast_nonneg p)
  have w2 := Int.mul_le_mul_of_nonneg_left w.2 (Int.natCast_nonneg p)
  simp only [dot,liftSlope,radius,Int.natCast_add,Int.mul_add,Int.neg_mul,Int.mul_neg,
    Int.mul_comm v.1 (q:Int), Int.mul_comm v.2 (p:Int), ← Int.mul_assoc,
    Int.mul_comm (q:Int) (p:Int)] at u1 u2 w1 w2 ⊢
  omega

def profileBound (p q : Nat) (v : Site) : Nat := toll (p+q) 0 + radius v

/-- The box of possible integer labels for an affine profile. -/
theorem profile_bound (hp : 0 < p) (hq : 0 < q) (ha : Affine p q v f)
    (hf : Good b f) (zero : f O = 0) (hx : x ∈ residuesBox p q) :
    (f x).natAbs ≤ profileBound p q v := by
  have cp := corr_osc hp hq ha hf x O
  have cn := corr_osc hp hq ha hf O x
  have dotB := dot_class v x hx
  have cpq : (0 : Int) < (p:Int)*q := Int.mul_pos (by omega) (by omega)
  have lo : (p:Int)*q*(-(profileBound p q v : Int)) ≤ (p:Int)*q*f x := by
    simp only [corr,zero,Int.mul_zero,dot_zero,profileBound,Int.natCast_add,
      Int.mul_neg,Int.mul_add] at cp cn ⊢
    omega
  have hi : (p:Int)*q*f x ≤ (p:Int)*q*profileBound p q v := by
    simp only [corr,zero,Int.mul_zero,dot_zero,profileBound,Int.natCast_add,Int.mul_add] at cp cn ⊢
    omega
  have := Int.le_of_mul_le_mul_left lo cpq
  have := Int.le_of_mul_le_mul_left hi cpq
  omega

end Arena.Finite
