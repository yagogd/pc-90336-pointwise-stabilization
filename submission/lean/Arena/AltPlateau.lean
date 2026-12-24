import Arena.AltApprox
import Arena.TiltMax

/-! Synchronized approximate plateaux of finitely many running maxima.
The window is chosen independently of the rational tilt denominator. -/
namespace Arena.Alt
open Arena.Slope

variable {I : Type}

private def total (a : I → Int) : List I → Int
  | [] => 0
  | i::l => a i + total a l

private theorem total_nonneg {a : I → Int} {l : List I} (h : ∀ i ∈ l, 0 ≤ a i) :
    0 ≤ total a l := by
  induction l with
  | nil => exact Int.le_refl _
  | cons i l ih =>
    rw [total]
    exact Int.add_nonneg (h i (by simp)) (ih (fun j hj => h j (by simp [hj])))

private theorem total_single {a : I → Int} {l : List I} (h : ∀ i ∈ l, 0 ≤ a i)
    {i : I} (m : i ∈ l) : a i ≤ total a l := by
  induction l with
  | nil => simp at m
  | cons j l ih =>
    have tail (k : I) (hk : k ∈ l) : 0 ≤ a k := h k (by simp [hk])
    rw [total]
    rcases List.mem_cons.mp m with rfl | m
    · have := total_nonneg tail
      omega
    have := ih tail m
    have := h j (by simp)
    omega

private theorem total_upper {a : I → Int} {l : List I} {K : Int}
    (h : ∀ i ∈ l, a i ≤ K) : total a l ≤ ↑l.length*K := by
  induction l with
  | nil => simp [total]
  | cons i l ih =>
    have := ih (fun j hj => h j (by simp [hj]))
    have := h i (by simp)
    rw [total,List.length_cons,Int.natCast_succ,Int.add_mul,Int.one_mul]
    omega

private theorem total_diff (a b : I → Int) (l : List I) :
    total (fun i => a i-b i) l = total a l - total b l := by
  induction l with
  | nil => simp [total]
  | cons i l ih =>
    simp only [total,ih]
    omega

def plateauLength (l : List I) (C R : Nat) := R * (l.length * (2*C)) + 1

private theorem flat_step (l : List I) (C R : Nat) {N : Int} (hN : 0 < N)
    (a : Nat → I → Int)
    (lo : ∀ i ∈ l, 0 ≤ a 0 i)
    (hi : ∀ i ∈ l, a (plateauLength l C R) i ≤ (2*(C:Int))*N)
    (inc : ∀ j, j < plateauLength l C R → ∀ i ∈ l, a j i ≤ a (j+1) i) :
    ∃ j, j < plateauLength l C R ∧
      ∀ i ∈ l, (R:Int)*(a (j+1) i-a j i) < N := by
  let T := plateauLength l C R
  apply Classical.byContradiction
  intro no
  have grow (t : Nat) (ht : t ≤ T) : (t:Int)*N ≤ (R:Int)*total (a t) l := by
    induction t with
    | zero =>
      rw [Int.natCast_zero, Int.zero_mul]
      exact Int.mul_nonneg (Int.natCast_nonneg _) (total_nonneg lo)
    | succ t ih =>
      have lt : t < plateauLength l C R := ht
      have ex : ∃ i ∈ l, N ≤ (R:Int)*(a (t+1) i-a t i) := by
        apply Classical.byContradiction
        intro no'
        exact no ⟨t,lt,fun i hi => Int.lt_of_not_ge (fun e => no' ⟨i,hi,e⟩)⟩
      obtain ⟨i,hi,g⟩ := ex
      have h := total_single (a:=fun j => a (t+1) j - a t j)
        (fun j hj => by have := inc t lt j hj; omega) hi
      rw [total_diff] at h
      have pay := Int.mul_le_mul_of_nonneg_left h (Int.natCast_nonneg R)
      rw [Int.mul_sub (R:Int) (total _ _)] at pay
      have := ih (by omega)
      rw [Int.natCast_succ,Int.add_mul,Int.one_mul]
      omega
  have cost := grow T (Nat.le_refl _)
  have ub := Int.mul_le_mul_of_nonneg_left (total_upper hi) (Int.natCast_nonneg R)
  have e : (T:Int)*N = (R:Int)*(l.length*(2*(C:Int)*N)) + N := by
    simp only [T,plateauLength,Int.natCast_add,Int.natCast_mul,Int.natCast_one]
    grind
  unfold T at *
  omega

/-- All indices get witnesses strictly inside the same outer window.
The cost of all changes in the following W columns is below N/R for
each index separately. -/
theorem plateau (l : List I) (C R W : Nat) {N : Int} (hN : 0 < N)
    (a : I → Int → Int)
    (lo : ∀ i ∈ l, -((C:Int)*N) ≤ a i 0)
    (hi : ∀ i ∈ l, ∀ y : Int, y.natAbs ≤ plateauLength l C R * W → a i y ≤ (C:Int)*N) :
    ∃ r : Nat, r + W ≤ plateauLength l C R * W ∧
      ∀ i ∈ l, ∃ y : Int, y.natAbs ≤ r ∧
        ∀ z : Int, z.natAbs ≤ r + W → (R:Int)*(a i z-a i y) < N := by
  let T := plateauLength l C R
  have one (j : Nat) (i : I) : ∃ y : Int, y.natAbs ≤ min j T * W ∧
      ∀ z : Int, z.natAbs ≤ min j T * W → a i z ≤ a i y ∨ i ∉ l := by
    by_cases h : i ∈ l
    · obtain ⟨y,hy,hu⟩ := intMax (fun y : Int => y.natAbs ≤ min j T * W) (a i)
        0 (by simp) ((C:Int)*N) (fun z hz => hi i h z (Nat.le_trans hz
          (Nat.mul_le_mul_right W (Nat.min_le_right j T))))
      exact ⟨y,hy,fun z hz => .inl (hu z hz)⟩
    exact ⟨0,by simp,fun _ _ => .inr h⟩
  have ex (j : Nat) := Classical.axiomOfChoice (one j)
  obtain ⟨y,hy⟩ := Classical.axiomOfChoice ex
  have lim (j : Nat) (hj : j ≤ T) (i : I) : (y j i).natAbs ≤ j * W := by
    simpa only [Nat.min_eq_left hj] using (hy j i).1
  have up (j : Nat) (hj : j ≤ T) (i : I) (hi : i ∈ l) (z : Int) (hz : z.natAbs ≤ j*W) :
      a i z ≤ a i (y j i) := by
    exact ((hy j i).2 z (by rw [Nat.min_eq_left hj]; exact hz)).resolve_right (fun hn => hn hi)
  let b (j : Nat) (i : I) := a i (y j i) + (C:Int)*N
  have base (i : I) (h : i ∈ l) : 0 ≤ b 0 i := by
    have := up 0 (Nat.zero_le _) i h 0 (by simp)
    have := lo i h
    unfold b
    omega
  have top (i : I) (h : i ∈ l) : b T i ≤ 2*(C:Int)*N := by
    have := hi i h _ (lim T (Nat.le_refl _) i)
    rw [Int.mul_assoc]
    unfold b
    omega
  have monotone (j : Nat) (hj : j < T) (i : I) (h : i ∈ l) : b j i ≤ b (j+1) i := by
    have := up (j+1) hj i h (y j i) (Nat.le_trans (lim _ (by omega) i)
      (Nat.mul_le_mul_right W (Nat.le_succ j)))
    unfold b
    omega
  obtain ⟨j,hj,flat⟩ := flat_step l C R hN b base top monotone
  refine ⟨j*W,by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hj,?_⟩
  intro i h
  refine ⟨y j i,lim _ (Nat.le_of_lt hj) i,?_⟩
  intro z hz
  have e := up (j+1) hj i h z (by rw [Nat.succ_mul]; exact hz)
  have h' := flat i h
  unfold b at h'
  exact Int.lt_of_le_of_lt (Int.mul_le_mul_of_nonneg_left (by omega)
    (Int.natCast_nonneg _)) h'

end Arena.Alt
