import Arena.SixOne
import Arena.Threshold

/-! A regression on both actual functions, at the same two-by-three
background. These equalities follow by proof, without attempting the
large general certificate enumeration on this example. -/
namespace Arena.Six
open Arena.Torus

theorem pc_answers :
    Runtime.pc (table,[(source,1)]) = true ∧ Runtime.pc (table,[(source,2)]) = false := by
  constructor
  · apply (Runtime.pc_correct _).mpr
    change ¬ InfiniteAt (add (raw table) source 1) O
    rw [raw_table]
    exact fun h => no_explosion_iff.mpr ⟨_,single⟩ (propagates h)
  · apply Bool.eq_false_iff.mpr
    intro h
    have low := (Runtime.pc_correct _).mp h
    change ¬ InfiniteAt (add (raw table) source 2) O at low
    rw [raw_table] at low
    exact low (double O)

theorem levine_answer : Runtime.levine table = true := by
  apply (Runtime.levine_iff table).mpr
  rw [decoded,explosive_iff_some_list]
  exact ⟨[(source,2)],double⟩

/-- Move the physical source to the origin by translating both columns. -/
def centered : Input := (1,2,[[3,3,0],[3,2,3]])

theorem centered_value (x : Site) : background centered x = base (E x) := by
  obtain ⟨i,j⟩ := x
  have h : i % 2 = 0 ∨ i % 2 = 1 := by omega
  have e : (i+1) % 2 = 0 ↔ ¬ i % 2 = 0 := by omega
  have k : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
  change ((([[3,3,0],[3,2,3]] : List (List Nat)).getD (i % 2).toNat []).getD
    (j % 3).toNat 0) % 4 = base (i+1,j)
  rcases h with h | h <;> rcases k with k | k | k <;> simp [base,h,k,e]

theorem centered_count (m t : Nat) (x : Site) :
    count (add (background centered) O m) t x = count (add base source m) t (E x) := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    have e : E x = source ↔ x = O := by simp [E,source,O,Prod.ext_iff]
    have w : E (W x) = W (E x) := by simp [E,W]
    simp only [count,step,enabled,incoming,ih,w,add,centered_value,e]
    rfl

theorem centered_explosion (m : Nat) :
    Explodes (add (background centered) O m) ↔ Explodes (add base source m) := by
  have hit : InfiniteAt (add (background centered) O m) O ↔
      InfiniteAt (add base source m) (E O) := by
    simp only [InfiniteAt,centered_count]
  exact ⟨fun h => propagates (hit.mp (h O)),fun h => propagates (hit.mpr (h (E O)))⟩

theorem first_mass : Runtime.threshold centered = 2 := by
  have one := Runtime.threshold_exact centered 1 (by decide)
  have two := Runtime.threshold_exact centered 2 (by decide)
  rw [wordExplodes_iff,centered_explosion] at one two
  have fail := no_explosion_iff.mpr ⟨_,single⟩
  have pos := two.mp double
  exact Nat.le_antisymm pos.2 (by
    have := mt one.mpr fail
    omega)

#print axioms pc_answers
#print axioms levine_answer
#print axioms first_mass
end Arena.Six
