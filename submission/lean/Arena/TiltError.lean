import Arena.TiltBand

/-! Estimates for integer roundings of affine rational functions.
The scale k is kept explicit in all inequalities. -/
namespace Arena.Slope

def Near (f : Signed) (k : Int) (a : Signed) : Prop :=
  ∃ B : Nat, ∀ x, (k*f x - a x).natAbs ≤ B

def Rate (p q : Nat) (t : Site) (f : Signed) (n k : Int) : Prop :=
  Near f k (fun x => n*level p q t x)

variable {f g a c : Signed} {p q : Nat} {t v s x y : Site} {n m k d : Int}

theorem Near.plus (hf : Near f k a) (C : Int) : Near (fun x => f x + C) k a := by
  obtain ⟨B,hB⟩ := hf
  refine ⟨B+(k*C).natAbs,fun x => ?_⟩
  have := hB x; dsimp only; rw [Int.mul_add]; omega

theorem Near.rescale (hf : Near f k a) (d : Int) :
    Near f (d*k) (fun x => d*a x) := by
  obtain ⟨B,hB⟩ := hf
  refine ⟨d.natAbs*B,fun x => ?_⟩
  dsimp only; rw [Int.mul_assoc,← Int.mul_sub,Int.natAbs_mul]
  exact Nat.mul_le_mul_left _ (hB x)

theorem Near.close (hf : Near f k a) (hg : Near g k c) :
    ∃ B : Nat, ∀ x, (k*(f x - g x) - (a x - c x)).natAbs ≤ B := by
  obtain ⟨B,hB⟩ := hf
  obtain ⟨C,hC⟩ := hg
  refine ⟨B+C,fun x => ?_⟩
  have := hB x; have := hC x; rw [Int.mul_sub]; omega

theorem Near.floor (hf : Near f 1 a) (hk : 0 < k) : Near (fun x => f x/k) k a := by
  obtain ⟨B,hB⟩ := hf
  refine ⟨B+k.natAbs,fun x => ?_⟩
  have h1 := Int.emod_add_mul_ediv (f x) k
  have h2 := Int.emod_nonneg (f x) (Int.ne_of_gt hk)
  have h3 := Int.emod_lt_of_pos (f x) hk
  have := hB x
  dsimp only; omega

theorem Affine.near (hf : Affine p q v f) (hp : 0 < p) (hq : 0 < q) :
    Near f 1 (fun x => dot v (cell p q x)) := by
  obtain ⟨B,hB⟩ := finite_signed_bound f (p+q)
  refine ⟨B,fun x => ?_⟩
  dsimp only; rw [hf.expand hp hq x,Int.one_mul,Int.add_sub_cancel]
  exact hB _ (by have := rep_radius hp hq x; unfold Box; unfold radius at this; omega)

theorem Affine.rate (hf : Affine p q (times n (normal t)) f) (hp : 0 < p) (hq : 0 < q) :
    Rate p q t f n 1 := by
  simpa only [Rate,level,dot_left,normal_dot] using hf.near hp hq

theorem Rate.floor (hf : Rate p q t f n 1) (hk : 0 < k) :
    Rate p q t (fun x => f x/k) n k := Near.floor hf hk

theorem Rate.plus (hf : Rate p q t f n k) (C : Int) :
    Rate p q t (fun x => f x+C) n k := Near.plus hf C

theorem Rate.rescale (hf : Rate p q t f n k) (d : Int) : Rate p q t f (d*n) (d*k) := by
  simpa only [Rate,Int.mul_assoc] using Near.rescale hf d

theorem unscale_le {k z A : Int} (hk : 0 < k) (h : k*z ≤ A) : z ≤ A.natAbs := by
  by_cases hz : 0 ≤ z
  · have := Int.mul_le_mul_of_nonneg_right (show (1:Int) ≤ k by omega) hz
    omega
  · omega

theorem Rate.below (hf : Rate p q t f n k) (hk : 0 < k) (hn : 0 ≤ n) (A : Int) :
    ∃ B : Int, ∀ x, level p q t x ≤ A → f x ≤ B := by
  obtain ⟨B,hB⟩ := hf
  refine ⟨(n*A+B).natAbs,fun x hx => unscale_le hk ?_⟩
  have hx' := hB x
  dsimp only at hx'
  have := Int.mul_le_mul_of_nonneg_left hx hn
  omega

theorem Rate.bounded (hf : Rate p q t f n k) (hk : 0 < k) (r : Nat) :
    ∃ B : Nat, ∀ x, (level p q t x).natAbs ≤ r → (f x).natAbs ≤ B := by
  obtain ⟨B,hB⟩ := hf
  refine ⟨n.natAbs*r+B,fun x hx => ?_⟩
  have h1 := hB x
  have h2 : (n*level p q t x).natAbs ≤ n.natAbs*r := by
    rw [Int.natAbs_mul]; exact Nat.mul_le_mul_left _ hx
  have h3 : (k*f x).natAbs ≤ n.natAbs*r+B := by dsimp only at h1; omega
  rw [Int.natAbs_mul] at h3
  have hh := Nat.mul_le_mul_right (f x).natAbs (show 1 ≤ k.natAbs by omega)
  omega

theorem Rate.separate (hf : Rate p q t f n k) (hg : Rate p q t g m d)
    (hk : 0 < k) (hd : 0 < d) (gap : n*d < m*k) :
    ∃ A : Int, (∀ x, A ≤ level p q t x → f x ≤ g x) ∧
      ∀ x, level p q t x ≤ -A → g x ≤ f x := by
  have a := hf.rescale d
  have c := hg.rescale k
  rw [Int.mul_comm k d] at c
  obtain ⟨B,hB⟩ := Near.close c a
  have step : 1 ≤ k*m-d*n := by rw [Int.mul_comm k m,Int.mul_comm d n]; omega
  have pos := Int.mul_pos hd hk
  refine ⟨B,?_,?_⟩
  · intro x hx
    have low := Int.mul_le_mul_of_nonneg_right step (show 0 ≤ level p q t x by omega)
    rw [Int.one_mul,Int.sub_mul] at low
    have spec := hB x
    apply Int.le_of_not_gt; intro bad
    have := Int.mul_neg_of_pos_of_neg pos (show g x - f x < 0 by omega)
    omega
  · intro x hx
    have low := Int.mul_le_mul_of_nonneg_right step (show 0 ≤ -level p q t x by omega)
    rw [Int.one_mul,Int.mul_neg,Int.sub_mul] at low
    have spec := hB x
    apply Int.le_of_not_gt; intro bad
    have := Int.mul_pos pos (show 0 < g x - f x by omega)
    omega

end Arena.Slope
