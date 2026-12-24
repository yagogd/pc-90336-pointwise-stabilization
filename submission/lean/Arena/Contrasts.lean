import Arena.PaperExamples

/-! Two small examples separating the roles of the table and the deposits.
The physical sites (0,0) and (2,0) have the same residue. A second example
uses an unstable periodic table whose first round leaves height three. -/
namespace Arena.Contrasts
open Questions

def board (x : Site) : Nat := if (x.1 + x.2) % 2 = 0 then 2 else 3

theorem separate (z : Site) (nz : z ≠ O) (even : (z.1+z.2) % 2 = 0) :
    Stable (deposit board [(O,1),(z,1)]) := by
  intro x
  by_cases a : x = O
  · subst x
    have ne := Ne.symm nz
    simp [deposit,add,ne]
    decide
  by_cases b : x = z
  · subst x
    simp [deposit,add,board,even,nz]
  simp [deposit,add,a,b,board]
  split <;> decide

private theorem hot (j : Int) : ∃ i : Int, i.natAbs ≤ 1 ∧ 3 ≤ board (i,j) := by
  by_cases e : j % 2 = 0
  · exact ⟨1,by decide,by simp [board,show (1+j)%2 ≠ 0 by omega]⟩
  · exact ⟨0,by decide,by simp [board,e]⟩

theorem together : Explodes (add board O 2) := by
  apply Classical.byContradiction
  intro no
  obtain ⟨v,hv⟩ := odometer_of_not_explodes no
  obtain ⟨z,hz⟩ := hv.has_zero
  have st : Stabilizer board v := stab_mono (fun y => Nat.le_add_right _ _) hv.1
  have hi (y : Site) : 2 ≤ board y := by unfold board; split <;> decide
  have hc : HotCols board 1 := by
    intro i
    obtain ⟨j,hj,b⟩ := hot i
    exact ⟨j,hj,by simpa only [board,Int.add_comm i j] using b⟩
  have h0 : 0 < v (0,0) := by
    have h := hv.1 O
    change 4 + incoming v (0,0) ≤ 4 * v (0,0) + 3 at h
    omega
  have seg (i : Int) (h : i.natAbs ≤ 1) : 0 < v (i,0) := by
    have val : i = -1 ∨ i = 0 ∨ i = 1 := by omega
    rcases val with rfl | rfl | rfl
    · have h := st (-1,0)
      change 3 + (v (0,0) + v (-2,0) + v (-1,1) + v (-1,-1)) ≤ 4 * v (-1,0) + 3 at h
      omega
    · exact h0
    · have h := st (1,0)
      change 3 + (v (2,0) + v (0,0) + v (1,1) + v (1,-1)) ≤ 4 * v (1,0) + 3 at h
      omega
  exact Nat.ne_of_gt (hot_spread hi hot hc st seg z) hz

def alternating (x : Site) : Nat := if x.2 % 2 = 0 then 5 else 1

theorem first_round : Torus.state alternating 1 = fun _ => 3 := by
  funext x
  have e : Torus.state alternating 1 x = after alternating x := by
    have t := congrArg Prod.fst (rounds_eq alternating 1)
    exact (congrFun t x).symm
  rw [e]
  simp only [after,fires,alternating]
  by_cases h : x.2 % 2 = 0
  · simp [h, show (x.2+1)%2 ≠ 0 by omega, show (x.2-1)%2 ≠ 0 by omega]
  · simp [h, show (x.2+1)%2 = 0 by omega, show (x.2-1)%2 = 0 by omega]

theorem alternating_criterion (σ : Field) :
    Explodes (Torus.plus alternating σ) ↔ ∃ z, 0 < σ z := by
  rw [Torus.explosion_shift alternating σ 1, first_round]
  constructor
  · intro ex
    apply Classical.byContradiction
    intro no
    apply no_explosion_iff.mpr _ ex
    refine ⟨fun _ => 0,?_⟩
    intro y
    have e : σ y = 0 := Nat.eq_zero_of_not_pos (fun h => no ⟨y,h⟩)
    simp [Torus.plus,incoming,e]
  · rintro ⟨w,hw⟩
    apply Classical.byContradiction
    intro no
    obtain ⟨v,hv⟩ := odometer_of_not_explodes no
    obtain ⟨z,hz⟩ := hv.has_zero
    have hop (x : Site) (h : v x = 0) : v (E x) = 0 ∧ v (W x) = 0 ∧
        v (N x) = 0 ∧ v (S x) = 0 := by
      have := hv.1 x
      simp only [Torus.plus,incoming] at this
      omega
    have stop := site_induction (fun x => v x = 0) hz hop w
    have h := hv.1 w
    simp only [Torus.plus] at h
    omega

/-- Re-centre the same checkerboard at a site of height three. -/
def reversed (x : Site) : Nat := if (x.1 + x.2) % 2 = 0 then 3 else 2

theorem board_threshold (m : Nat) : Explodes (add board O m) ↔ 2 ≤ m := by
  constructor
  · intro ex
    by_contra h
    apply no_explosion_iff.mpr _ ex
    refine ⟨_,stable_zero ?_⟩
    intro x
    by_cases same : x = O
    · subst x
      change 2 + m ≤ 3
      omega
    · simp [add,same,board]
      split <;> decide
  · intro hm
    apply explodes_iff.mpr
    rintro ⟨v,hv⟩
    apply explodes_iff.mp together
    refine ⟨v,stab_mono ?_ hv⟩
    intro x
    simp only [add]
    split <;> omega

private theorem hot_rev (j : Int) : ∃ i : Int, i.natAbs ≤ 1 ∧ 3 ≤ reversed (i,j) := by
  by_cases e : j % 2 = 0
  · exact ⟨0,by decide,by simp [reversed,e]⟩
  · exact ⟨1,by decide,by simp [reversed,show (1+j)%2 = 0 by omega]⟩

theorem reversed_threshold (m : Nat) : Explodes (add reversed O m) ↔ 5 ≤ m := by
  constructor
  · intro ex
    by_contra h
    apply no_explosion_iff.mpr _ ex
    refine ⟨fun x => if x = O then 1 else 0,?_⟩
    rintro ⟨x,y⟩
    simp only [add,reversed,incoming,E,W,N,S,O,Prod.mk.injEq]
    split_ifs <;> omega
  · intro hm
    apply Classical.byContradiction
    intro no
    obtain ⟨v,hv⟩ := odometer_of_not_explodes no
    obtain ⟨z,hz⟩ := hv.has_zero
    have st : Stabilizer reversed v := stab_mono (fun y => Nat.le_add_right _ _) hv.1
    have hi (y : Site) : 2 ≤ reversed y := by unfold reversed; split <;> decide
    have hc : HotCols reversed 1 := by
      intro i
      obtain ⟨j,hj,b⟩ := hot_rev i
      exact ⟨j,hj,by simpa only [reversed,Int.add_comm i j] using b⟩
    have h0 : 2 ≤ v (0,0) := by
      have h := hv.1 O
      change 3 + m + incoming v (0,0) ≤ 4 * v (0,0) + 3 at h
      omega
    have seg (i : Int) (h : i.natAbs ≤ 1) : 0 < v (i,0) := by
      have val : i = -1 ∨ i = 0 ∨ i = 1 := by omega
      rcases val with rfl | rfl | rfl
      · have h := st (-1,0)
        change 2 + (v (0,0) + v (-2,0) + v (-1,1) + v (-1,-1)) ≤ 4 * v (-1,0) + 3 at h
        omega
      · omega
      · have h := st (1,0)
        change 2 + (v (2,0) + v (0,0) + v (1,1) + v (1,-1)) ≤ 4 * v (1,0) + 3 at h
        omega
    exact Nat.ne_of_gt (hot_spread hi hot_rev hc st seg z) hz

end Arena.Contrasts
