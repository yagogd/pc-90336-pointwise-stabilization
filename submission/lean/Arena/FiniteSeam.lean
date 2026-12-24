import Arena.FiniteChambers

/-! A bounded alphabet yields a fixed positive gap between equal letters
at arbitrarily large indices. Letters below are entire finite collars,
so the same displacement works for both ends of a finite surgery. -/

namespace Arena.Finite

open Slope Alt

theorem repeating_gap {α : Type} (L : List α) (F : Nat → α) (mem : ∀ i, F i ∈ L) :
    ∃ r : Nat, 0 < r ∧ ∀ T : Nat, ∃ i ≥ T, F i = F (i+r) := by
  apply Classical.byContradiction
  intro no
  let cut := fun r j : Nat => 0 < r → ∀ i ≥ j, F i ≠ F (i+r)
  have ex (r : Nat) : ∃ n, ∀ j ≥ n, cut r j := by
    by_cases small : 0 < r
    · have h : ¬ ∀ T : Nat, ∃ i ≥ T, F i = F (i+r) := fun h => no ⟨r,small,h⟩
      obtain ⟨n,stop⟩ := Classical.not_forall.mp h
      exact ⟨n,fun j hj _ i hi eq => stop ⟨i,Nat.le_trans hj hi,eq⟩⟩
    exact ⟨0,fun _ _ h => (small h).elim⟩
  obtain ⟨n,hn⟩ := finite_sync cut ex (List.range (L.length+1))
  obtain ⟨i,j,lt,small,e⟩ :=
    Point.finite_repeat L (fun k => F (n+k)) (fun k => mem _)
  apply hn n (Nat.le_refl _) (j-i) (List.mem_range.mpr (by omega))
    (by omega) (n+i) (by omega)
  rw [show n+i+(j-i) = n+j by omega]
  exact e

def Seam (u : Field) (n X : Site) (W r : Nat) (T : Int) : Prop :=
  ∀ x, (projection n x).natAbs ≤ W → (projection X x - T).natAbs ≤ radius X →
    u x = u (shift x (times r X))

variable {u : Field} {n X : Site} {K l : Nat}

theorem seams_unbounded (bound : ∀ x, u x ≤ K) (nx : X ≠ O)
    (orth : projection n X = 0) (det : determinant n X ≠ 0)
    (hl : 0 < l) (W : Nat) :
    ∃ r : Nat, 0 < r ∧ l ∣ r ∧ ∀ M : Nat, ∃ T : Int, M ≤ T ∧ Seam u n X W r T := by
  let R := (radius n + radius X)*(W+radius X)
  let z := fun i : Nat => times (i*l : Nat) X
  obtain ⟨tab,h⟩ := Classical.axiomOfChoice (fun i =>
    table_exists (fun x => u (shift x (z i))) K (fortSquare R))
  obtain ⟨r,pos,repeatAt⟩ :=
    repeating_gap (labelTables K (fortSquare R)) tab (fun i => (h i).1)
  refine ⟨r*l,Nat.mul_pos pos hl,Nat.dvd_mul_left _ _,fun M => ?_⟩
  obtain ⟨i,hi,eq⟩ := repeatAt M
  refine ⟨projection X (z i),?_,?_⟩
  · have v := Nat.mul_le_mul_left i hl
    rw [Nat.mul_one] at v
    have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ projection X X by
      have := Point.self_pos nx; omega) (Int.natCast_nonneg (i*l))
    rw [Int.mul_one] at this
    change (M:Int) ≤ dot X (times (i*l : Nat) X)
    rw [dot_times]
    change _ ≤ _ * projection X X
    omega
  · intro x hn hx
    let y := vec (z i) x
    have near : Point.NearBox n X (W+radius X) y := by
      have a : projection n y = projection n x := by
        change dot n (vec _ _) = dot n _
        change dot n X = 0 at orth
        rw [dot_vec,show dot n (z i) = 0 by unfold z; rw [dot_times,orth,Int.mul_zero],Int.sub_zero]
      have g : projection X y = projection X x - projection X (z i) := dot_vec ..
      unfold Point.NearBox
      rw [a,g]
      omega
    have small : radius y ≤ R := Point.NearBox.radius_bound det near
    have a := (h i).2 y (Point.radius_mem small)
    have b := (h (i+r)).2 y (Point.radius_mem small)
    rw [eq] at a
    have same : u (shift y (z i)) = u (shift y (z (i+r))) := by
      simpa only [Nat.min_eq_left (bound _)] using a.symm.trans b
    have back : shift y (z i) = x := by rw [shift_comm]; exact plus_vec ..
    have more : z (i+r) = shift (z i) (times (r*l : Nat) X) := by
      unfold z; rw [Nat.add_mul,Int.natCast_add,times_add]
    rwa [more,← shift_assoc,back] at same

end Arena.Finite
