import Arena.FinitePresburgerSub
import Arena.Envelope

/-! A finite set of affine candidates for an integer quantifier.

Among all solutions choose one with minimum absolute value. A step by
the product of the moduli towards zero preserves all divisibility tests,
including their negations. Either the solution lies in the central window,
or this step crosses the boundary of an inequality. Its signed slack is
then bounded by the stride times the absolute coefficient. Enumerating
all such slacks gives candidates with no division by a variable. -/

namespace Arena.Presburger

def stride (c : Clause) : Nat :=
  c.foldr (fun l n => if l.1 = 0 then n else l.1*n) 1

def window (d : Nat) : List Int := (List.range (d+d+1)).map fun j : Nat => (j:Int)-d

def boundary (i : Nat) (l : Lit) (z : Int) : Candidate :=
  ((coeff i l).natAbs,if coeff i l < 0 then Linear.sub (rest i l) (Linear.const z)
    else Linear.sub (Linear.const z) (rest i l))

def candidates (i : Nat) (c : Clause) : List Candidate :=
  (window (stride c)).map (fun x => (1,Linear.const x)) ++
    (c.filter (fun l => decide (l.1 = 0 ∧ coeff i l ≠ 0))).flatMap fun l =>
      (window ((coeff i l).natAbs * stride c)).map (boundary i l)

variable {c : Clause} {l : Lit} {ρ : Env} {x y d : Int} {i n : Nat} {w : Candidate}

theorem stride_pos (c : Clause) : 0 < stride c := by
  induction c with
  | nil => exact Nat.succ_pos _
  | cons l c ih =>
    change 0 < (if l.1 = 0 then stride c else l.1 * stride c)
    split
    · exact ih
    · exact Nat.mul_pos (by omega) ih

theorem stride_mod (hl : l ∈ c) (hm : l.1 ≠ 0) : l.1 ∣ stride c := by
  induction c with
  | nil => simp at hl
  | cons k c ih =>
    change l.1 ∣ (if k.1 = 0 then stride c else k.1 * stride c)
    rcases List.mem_cons.mp hl with rfl|e
    · rw [ite_eq_right hm]
      exact Nat.dvd_mul_right _ _
    · split
      · exact ih e
      · exact Nat.dvd_trans (ih e) (Nat.dvd_mul_left _ _)

theorem mem_window : x ∈ window n ↔ x.natAbs ≤ n := by
  rw [window,List.mem_map]
  constructor
  · rintro ⟨j,hj,rfl⟩
    rw [List.mem_range] at hj
    omega
  · intro h
    exact ⟨(x+n).toNat,List.mem_range.mpr (by omega),by omega⟩

theorem candidate_pos (hw : w ∈ candidates i c) : 0 < w.1 := by
  rcases List.mem_append.mp hw with a|b
  · obtain ⟨x,_,rfl⟩ := List.mem_map.mp a
    exact Nat.succ_pos _
  · obtain ⟨l,hl,e⟩ := List.mem_flatMap.mp b
    have ne := (of_decide_eq_true (List.mem_filter.mp hl).2).2
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp e
    unfold boundary
    simp only
    omega

theorem boundary_eq (l : Lit) (ρ : Env) (i : Nat) (x : Int) :
    let w := boundary i l (value l.2.2 (put ρ i x))
    value w.2 ρ = (w.1:Int)*x := by
  dsimp only [boundary]
  split
  next neg =>
    rw [value_sub,value_const,value_put,
      show ((coeff i l).natAbs:Int) = -coeff i l by omega,Int.neg_mul]
    omega
  next pos =>
    rw [value_sub,value_const,value_put,
      show ((coeff i l).natAbs:Int) = coeff i l by omega]
    omega

theorem value_shift (l : Lit) (ρ : Env) (i : Nat) (x d : Int) :
    value l.2.2 (put ρ i (x+d)) = value l.2.2 (put ρ i x) + coeff i l*d := by
  rw [value_put,value_put,Int.mul_add]
  omega

theorem crossed (hl : l ∈ c) (hd : d.natAbs = stride c)
    (ok : Holds l (put ρ i x)) (no : ¬ Holds l (put ρ i (x+d))) :
    l.1 = 0 ∧ coeff i l ≠ 0 ∧
      (value l.2.2 (put ρ i x)).natAbs ≤ (coeff i l).natAbs * stride c := by
  unfold Holds at ok no
  rw [value_shift] at no
  by_cases hm : l.1 = 0
  · rw [hm,atom_zero] at ok no
    refine ⟨hm,?_,?_⟩
    · intro h
      rw [h,Int.zero_mul,Int.add_zero] at no
      exact no ok
    · rw [← hd,← Int.natAbs_mul]
      by_cases pos : l.2.1 = true
      · have := ok.mp pos
        have hn : ¬ 0 ≤ value l.2.2 (put ρ i x) + coeff i l*d :=
          fun h => no ⟨fun _ => h,fun _ => pos⟩
        omega
      · have hn : ¬ 0 ≤ value l.2.2 (put ρ i x) := fun h => pos (ok.mpr h)
        have hp : 0 ≤ value l.2.2 (put ρ i x) + coeff i l*d := by
          apply Classical.byContradiction
          intro h
          exact no ⟨fun e => False.elim (pos e),fun e => False.elim (h e)⟩
        omega
  · have h : (l.1:Int) ∣ d := by
      rw [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast,hd]
      exact stride_mod hl hm
    have hv := Int.dvd_trans h (Int.dvd_mul_left (coeff i l) d)
    rw [atom_mod (Nat.pos_of_ne_zero hm),Int.dvd_add_left hv] at no
    rw [atom_mod (Nat.pos_of_ne_zero hm)] at ok
    exact False.elim (no ok)

theorem candidate_exists (ok : Valid c (put ρ i y)) :
    ∃ w ∈ candidates i c, ∃ x, value w.2 ρ = (w.1:Int)*x ∧ Valid c (put ρ i x) := by
  obtain ⟨x,hx,least⟩ := min_at (fun a => Valid c (put ρ i a)) Int.natAbs y ok
  by_cases small : x.natAbs ≤ stride c
  · exact ⟨(1,Linear.const x),
      List.mem_append_left _ (List.mem_map.mpr ⟨x,mem_window.mpr small,rfl⟩),
      x,by simp,hx⟩
  let d := if 0 < x then -(stride c:Int) else (stride c:Int)
  have hd : d.natAbs = stride c := by unfold d; split <;> omega
  have short : (x+d).natAbs < x.natAbs := by
    have := stride_pos c
    unfold d
    split <;> omega
  have bad : ∃ l ∈ c, ¬ Holds l (put ρ i (x+d)) := by
    apply Classical.byContradiction
    intro no
    exact Nat.not_le_of_lt short (least (x+d) fun l hl =>
      Classical.byContradiction fun n => no ⟨l,hl,n⟩)
  obtain ⟨l,hl,no⟩ := bad
  obtain ⟨zero,ne,bound⟩ := crossed hl hd (hx l hl) no
  refine ⟨boundary i l (value l.2.2 (put ρ i x)),?_,x,boundary_eq l ρ i x,hx⟩
  exact List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨l,List.mem_filter.mpr ⟨hl,decide_eq_true ⟨zero,ne⟩⟩,
      List.mem_map.mpr ⟨_,mem_window.mpr bound,rfl⟩⟩)

end Arena.Presburger
