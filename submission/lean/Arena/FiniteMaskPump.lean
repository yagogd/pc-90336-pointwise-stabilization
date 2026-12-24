import Arena.FiniteMaskRay

/-! A bounded pigeonhole argument on complete collars. The computed
ceiling bounds both cuts, allowing a designated occupied site beyond
the second cut to be pulled back along the strip. -/

namespace Arena.Finite.Mask

open Point Slope

def masks (xs : List Site) : List (List Site) :=
  xs.foldr (fun x ls => ls ++ ls.map (List.cons x)) [[]]

def collarRadius (L W : Nat) := (L+L)*(W+L+L)
def collarCount (L W : Nat) := (masks (fortSquare (collarRadius L W))).length
def ceiling (L W P M : Nat) := ((M+collarCount L W)*P)*(L*L)

def Matches (T : Site → Prop) (n X : Site) (L W : Nat) (t : Int) (z : Site) : Prop :=
  ∀ x, (projection n x).natAbs ≤ W+L → (projection X x-t).natAbs ≤ L →
    (T x ↔ T (shift x z))

variable {T : Site → Prop} {n X : Site} {L W P : Nat}

theorem masks_full (T : Site → Prop) (xs : List Site) :
    ∃ ys ∈ masks xs, ∀ x ∈ xs, (T x ↔ x ∈ ys) := by
  suffices ∃ ys ∈ masks xs, ∀ x, x ∈ ys ↔ x ∈ xs ∧ T x by
    obtain ⟨ys,hy,eq⟩ := this
    exact ⟨ys,hy,fun x hx => by rw [eq,and_iff_right hx]⟩
  induction xs with
  | nil => exact ⟨[],.head _,by simp⟩
  | cons x xs ih =>
    obtain ⟨ys,hy,eq⟩ := ih
    change ∃ zs ∈ masks xs ++ (masks xs).map (List.cons x), _
    by_cases tx : T x
    · refine ⟨x::ys,List.mem_append_right _ (List.mem_map.mpr ⟨ys,hy,rfl⟩),?_⟩
      intro y
      by_cases e : y = x
      · subst y; simp [tx]
      · simp only [List.mem_cons,or_iff_right e,eq]
    · refine ⟨ys,List.mem_append_left _ hy,?_⟩
      intro y
      by_cases e : y = x
      · subst y; simp [tx,eq]
      · simp only [List.mem_cons,or_iff_right e,eq]

theorem Axis.match (u : Axis L n X) (T : Site → Prop) (hP : 0 < P) (W M : Nat) :
    ∃ (t : Int) (k : Nat), M ≤ t ∧ 0 < k ∧ P ∣ k ∧
      t + projection X (times k X) ≤ ceiling L W P M ∧ Matches T n X L W t (times k X) := by
  let R := collarRadius L W
  let jmp (i : Nat) := (M+i)*P
  let z (i : Nat) := times (jmp i) X
  obtain ⟨tab,h⟩ := Classical.axiomOfChoice (fun i =>
    masks_full (fun x => T (shift x (z i))) (fortSquare R))
  obtain ⟨i,j,lt,last,eq⟩ := finite_repeat (masks (fortSquare R)) tab (fun i => (h i).1)
  let k := (j-i)*P
  have more : z j = shift (z i) (times k X) := by
    have e : jmp j = jmp i + k := by unfold jmp k; rw [← Nat.add_mul]; congr 1; omega
    unfold z
    rw [e,Int.natCast_add,times_add]
  have pos : 0 < k := Nat.mul_pos (by omega) hP
  have e (i : Nat) : projection X (z i) = (jmp i : Int)*projection X X := projection_sc ..
  refine ⟨projection X (z i),k,?_,pos,Nat.dvd_mul_left _ _,?_,?_⟩
  · have a := Nat.mul_le_mul_left (M+i) hP
    rw [Nat.mul_one] at a
    have b := Int.mul_le_mul_of_nonneg_left (show 1 ≤ projection X X by
      have := self_pos u.nx; omega) (Int.natCast_nonneg (jmp i))
    rw [Int.mul_one] at b
    rw [e]
    unfold jmp at *
    omega
  · rw [← projection_shift,← more,e]
    have a : jmp j ≤ (M+collarCount L W)*P := Nat.mul_le_mul_right _ (Nat.add_le_add_left last M)
    have b := Nat.le_trans (projection_size X X) (Nat.mul_le_mul u.bx u.bx)
    have bound := Nat.mul_le_mul a b
    rw [← Int.natAbs_natCast (jmp j),← Int.natAbs_mul] at bound
    unfold ceiling
    omega
  · intro x hn hx
    let y := vec (z i) x
    have near : NearBox n X (W+L+L) y := by
      have a : projection n y = projection n x := by
        change dot n (vec _ _) = dot n _
        have orth : dot n X = 0 := u.orth
        rw [dot_vec,show dot n (z i) = 0 by unfold z; rw [dot_times,orth,Int.mul_zero],Int.sub_zero]
      have g : projection X y = projection X x - projection X (z i) := dot_vec ..
      exact ⟨by omega,by omega⟩
    have small : radius y ≤ R := Nat.le_trans (NearBox.radius_bound u.det near)
      (Nat.mul_le_mul_right _ (Nat.add_le_add u.bn u.bx))
    have mem : y ∈ fortSquare R := (mem_fortSquare ..).mpr (by unfold radius at small; omega)
    have a := (h i).2 y mem
    have b := (h j).2 y mem
    rw [eq] at a
    have same := a.trans b.symm
    have back : shift y (z i) = x := by rw [shift_comm]; exact plus_vec ..
    rwa [more,← shift_assoc,back] at same

end Arena.Finite.Mask
