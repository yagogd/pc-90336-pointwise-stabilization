import Arena.AltGame

/-! Simultaneous integer approximation by a bounded common denominator.
No real numbers are introduced. The approximation denominator may depend
on the values, its bound depends only on the list length and precision. -/
namespace Arena.Alt
variable {I : Type}

private def wordCode (r : Nat) (f : I → Nat) : List I → Nat
  | [] => 0
  | i::xs => f i + r * wordCode r f xs

private theorem code_lt {r : Nat} {f : I → Nat} (h : ∀ i, f i < r) (xs : List I) :
    wordCode r f xs < r^xs.length := by
  induction xs with
  | nil => simp [wordCode]
  | cons i l ih =>
    have := Nat.mul_le_mul_left r (Nat.succ_le_of_lt ih)
    rw [Nat.mul_succ] at this
    rw [wordCode,List.length_cons,Nat.pow_succ,Nat.mul_comm _ r]
    have := h i
    omega

private theorem code_eq {r : Nat} {f g : I → Nat} (hf : ∀ i, f i < r)
    (hg : ∀ i, g i < r) {xs : List I} (eq : wordCode r f xs = wordCode r g xs) :
    ∀ i ∈ xs, f i = g i := by
  induction xs with
  | nil => simp
  | cons i l ih =>
    rw [wordCode,wordCode] at eq
    have e := congrArg (· % r) eq
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf i),
      Nat.mod_eq_of_lt (hg i)] at e
    have he := Nat.eq_of_mul_eq_mul_left (by have := hf i; omega : 0 < r)
      (by omega : r * wordCode r f l = r * wordCode r g l)
    intro j h
    rcases List.mem_cons.mp h with rfl|hj
    · exact e
    exact ih he _ hj

private theorem repeat_code {r : Nat} (f : Nat → Nat) (h : ∀ i, f i < r) :
    ∃ i j, i < j ∧ j ≤ r ∧ f i = f j := by
  apply Classical.byContradiction
  intro no
  have unique : ((List.range (r+1)).map f).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    apply List.pairwise_lt_range.imp_of_mem
    intro i j _ hj lt eq
    exact no ⟨i, j, lt, Nat.le_of_lt_succ (List.mem_range.mp hj), eq⟩
  have sub : (List.range (r+1)).map f ⊆ List.range r := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact List.mem_range.mpr (h i)
  have := unique.length_le_of_subset sub
  simp at this
  omega

def Near (N r d A a : Int) : Prop :=
  -N < r * (N*a - d*A) ∧ r * (N*a - d*A) < N

/-- A common denominator and integer numerators for a finite set of values
A/N. The signed error of d*A/N compared with a is strictly less than 1/r. -/
theorem approximate (xs : List I) (A : I → Int) {N : Int} {r : Nat}
    (hN : 0 < N) (hr : 0 < r) :
    ∃ (d : Int) (a : I → Int), 0 < d ∧ d ≤ ↑(r^xs.length) ∧
      ∀ i ∈ xs, Near N r d (A i) (a i) := by
  let val (j : Nat) (i : I) := (j:Int)*A i % N
  let dig (j : Nat) (i : I) := ((r:Int) * val j i / N).toNat
  have box (j : Nat) (i : I) : 0 ≤ val j i ∧ val j i < N :=
    ⟨Int.emod_nonneg _ (Int.ne_of_gt hN),Int.emod_lt_of_pos _ hN⟩
  have range (j : Nat) (i : I) :
      0 ≤ (r:Int) * val j i / N ∧ (r:Int) * val j i / N < r :=
    ⟨(Int.le_ediv_iff_mul_le hN).mpr (by
      rw [Int.zero_mul]; exact Int.mul_nonneg (Int.natCast_nonneg _) (box j i).1),
      (Int.ediv_lt_iff_lt_mul hN).mpr (Int.mul_lt_mul_of_pos_left (box j i).2 (by omega))⟩
  have cap (j : Nat) (i : I) : dig j i < r := by
    have := range j i
    unfold dig; omega
  obtain ⟨l,h,lt,bd,same⟩ := repeat_code (fun j => wordCode r (dig j) xs)
    (fun j => code_lt (cap j) xs)
  let a (i : I) := ((h:Int)*A i)/N - ((l:Int)*A i)/N
  refine ⟨(h:Int)-l,a,by omega,by omega,?_⟩
  intro i hi
  have digit := code_eq (cap l) (cap h) same i hi
  have low (j : Nat) : (dig j i : Int)*N ≤ (r:Int) * val j i := by
    apply (Int.le_ediv_iff_mul_le hN).mp
    have := range j i
    unfold dig; omega
  have high (j : Nat) : (r:Int) * val j i < (dig j i:Int)*N + N := by
    rw [show (dig j i:Int)*N + N = ((dig j i:Int)+1)*N by rw [Int.add_mul, Int.one_mul]]
    apply (Int.ediv_lt_iff_lt_mul hN).mp
    unfold dig; omega
  have eq : N * a i - ((h:Int)-l)*A i = val l i-val h i := by
    have e := Int.emod_add_mul_ediv ((h:Int)*A i) N
    have f := Int.emod_add_mul_ediv ((l:Int)*A i) N
    unfold a val
    rw [Int.mul_sub,Int.sub_mul]
    omega
  have a₁ := low l
  have a₂ := high l
  have b₁ := low h
  have b₂ := high h
  rw [digit] at a₁ a₂
  rw [Near,eq,Int.mul_sub]
  omega

end Arena.Alt
