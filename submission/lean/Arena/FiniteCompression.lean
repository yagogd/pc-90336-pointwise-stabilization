import Arena.FortSearch

/-! Compact integer labellings for bounded difference comparisons.
A vacant interval can be erased until the full range fits in a box.
Strict inequalities and exact ties are preserved simultaneously. -/

namespace Arena.Finite

variable {α : Type}

def budget (s : List α) (w : Nat) : Nat := (s.length+1)*(w+1)

def Compares (s : List α) (w : Nat) (H : α → Int) (f : α → Nat) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, ∀ d : Int, d.natAbs ≤ w →
      (H x + d ≤ H y ↔ (f x:Int) + d ≤ f y)

theorem Compares.eq_iff {s : List α} {w : Nat} {H : α → Int} {f : α → Nat}
    (comp : Compares s w H f) {x y : α} (hx : x ∈ s) (hy : y ∈ s)
    {d : Int} (hd : d.natAbs ≤ w) :
    (H x + d = H y ↔ (f x:Int) + d = f y) := by
  have := comp x hx y hy d hd
  have := comp y hy x hx (-d) (by omega)
  omega

private theorem absBound (H : α → Int) (s : List α) :
    ∃ B : Nat, ∀ x ∈ s, (H x).natAbs ≤ B := by
  induction s with
  | nil => exact ⟨0,by simp⟩
  | cons x s ih =>
    obtain ⟨B,h⟩ := ih
    refine ⟨B+(H x).natAbs,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl|e
    · omega
    · have := h y e; omega

private theorem vacant (s : List α) (f : α → Nat) (w : Nat) :
    ∃ r : Nat, r+w+1 ≤ budget s w ∧ ∀ x ∈ s, f x < r ∨ r+w+1 ≤ f x := by
  have gap : ∃ k : Nat, k ≤ s.length ∧ ∀ x ∈ s, f x/(w+1) ≠ k := by
    apply Classical.byContradiction
    intro no
    have cover : List.range (s.length+1) ⊆ s.map (fun x => f x/(w+1)) := by
      intro i hi
      apply List.mem_map.mpr
      apply Classical.byContradiction
      intro miss
      exact no ⟨i,Nat.le_of_lt_succ (List.mem_range.mp hi),fun x hx e => miss ⟨x,hx,e⟩⟩
    have h := List.Nodup.length_le_of_subset List.nodup_range cover
    simp at h
    omega
  obtain ⟨k,hk,free⟩ := gap
  have eq : k*(w+1)+w+1 = (k+1)*(w+1) := by rw [Nat.succ_mul,Nat.add_assoc]
  refine ⟨k*(w+1),?_,?_⟩
  · rw [eq]
    exact Nat.mul_le_mul_right _ (Nat.succ_le_succ hk)
  intro x hx
  have := free x hx
  by_cases a : f x/(w+1) < k
  · exact .inl ((Nat.div_lt_iff_lt_mul (by omega)).mp a)
  · right
    rw [eq]
    exact (Nat.le_div_iff_mul_le (by omega)).mp (by omega)

/-- No sorting or choice of a generic order on the domain is needed. -/
theorem compress (s : List α) (w : Nat) (H : α → Int) :
    ∃ f : α → Nat, (∀ x ∈ s, f x ≤ budget s w) ∧ Compares s w H f := by
  let good (n : Nat) := ∃ f : α → Nat, (∀ x ∈ s, f x ≤ n) ∧ Compares s w H f
  obtain ⟨B,hB⟩ := absBound H s
  have init : good (2*B) := by
    refine ⟨fun x => (H x + B).toNat,?_,?_⟩
    · intro x hx
      have := hB x hx
      dsimp only
      omega
    · intro x hx y hy d hd
      have := hB x hx; have := hB y hy
      dsimp only
      omega
  obtain ⟨n,⟨f,hn,cmp⟩,minimal⟩ := min_at good id (2*B) init
  suffices n ≤ budget s w from ⟨f,fun x hx => Nat.le_trans (hn x hx) this,cmp⟩
  apply Nat.le_of_not_gt
  intro large
  obtain ⟨r,hr,gap⟩ := vacant s f w
  let g (x : α) := if f x < r then f x else f x - 1
  have lower : good (n-1) := by
    refine ⟨g,?_,?_⟩
    · intro x hx
      have := hn x hx
      unfold g
      split <;> omega
    · intro x hx y hy d hd
      rw [cmp x hx y hy d hd]
      have := gap x hx; have := gap y hy
      unfold g
      split <;> split <;> omega
  have : n ≤ n-1 := minimal _ lower
  omega

end Arena.Finite
