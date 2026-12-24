import Arena.AltAtlasPump
import Arena.TiltTriangle

/-! Synchronize arbitrary periods along a strip with ordinary rectangular
residues. Using k times the squared length of the tangent avoids a
primitivity assumption on the normal. -/
namespace Arena.Alt
open Arena.Point Arena.Slope

variable {u : Field} {X n x y : Site} {B T k P : Nat}

def Congruent (P : Nat) (x y : Site) : Prop :=
  ∃ w, y = shift x (times P w)

theorem Congruent.symm (h : Congruent P x y) : Congruent P y x := by
  obtain ⟨w,rfl⟩ := h
  exact ⟨neg w,by apply Prod.ext <;> simp only [shift,times,neg,Int.mul_neg] <;> omega⟩

theorem Congruent.of_residues (hp : 0 < P) (a : residue x.1 P = residue y.1 P)
    (d : residue x.2 P = residue y.2 P) : Congruent P x y := by
  have eq (z w : Int) (h : residue z P = residue w P) :
      w = z + (P:Int)*(w/P-z/P) := by
    have := residue_expand z hp
    have := residue_expand w hp
    rw [Int.mul_sub,Int.mul_comm (P:Int),Int.mul_comm (P:Int)]
    omega
  exact ⟨(y.1/P-x.1/P,y.2/P-x.2/P),Prod.ext (eq _ _ a) (eq _ _ d)⟩

theorem Congruent.step (h : Congruent P x y) (period : k*(projection X X).natAbs ∣ P)
    (pos : 0 < k) (nx : X ≠ O) (det : determinant n X ≠ 0) (orth : projection n X = 0)
    (eq : projection n x = projection n y) (le : projection X x ≤ projection X y) :
    ∃ j : Nat, y = shift x (times (j*k : Nat) X) := by
  obtain ⟨w,ew⟩ := h
  obtain ⟨r,er⟩ := period
  let j := (r:Int) * projection X w
  have xx := self_pos nx
  have eval' : projection X y = projection X x + j*k*projection X X := by
    rw [ew,projection_shift,show projection X (times P w) = _ from projection_sc X P w,
      er,Int.natCast_mul,Int.natCast_mul,show ((projection X X).natAbs:Int) = projection X X by omega]
    unfold j
    grind
  have nj : 0 ≤ j := by
    apply Int.le_of_mul_le_mul_right _ (Int.mul_pos (show 0 < (k:Int) by omega) xx)
    rw [Int.zero_mul,← Int.mul_assoc]
    omega
  let z := shift x (times (j.toNat*k : Nat) X)
  have ex : dot X (vec y z) = 0 := by
    rw [dot_vec]
    change projection X z - projection X y = 0
    rw [show projection X z = _ from projection_shift X x _,
      show projection X (times (j.toNat*k : Nat) X) = _ from projection_sc _ _ _,
      Int.natCast_mul,Int.toNat_of_nonneg nj]
    omega
  have en : dot n (vec y z) = 0 := by
    rw [dot_vec]
    change projection n z - projection n y = 0
    rw [show projection n z = _ from projection_shift n x _,
      show projection n (times (j.toNat*k : Nat) X) = _ from projection_sc _ _ _,
      orth,Int.mul_zero,Int.add_zero,eq,Int.sub_self]
  have zero := dot_independent det en ex
  exact ⟨j.toNat,by change y = z; rw [← plus_vec y z,zero,shift_O]⟩

theorem Tail.many (h : Tail u n X B T k) (nx : X ≠ O) (orth : projection n X = 0)
    (small : (projection n x).natAbs ≤ B) (high : T ≤ projection X x) (j : Nat) :
    u x = u (shift x (times (j*k : Nat) X)) := by
  induction j with
  | zero => simp [shift_O]
  | succ j ih =>
    rw [Nat.succ_mul,Int.natCast_add,times_add,← shift_assoc]
    apply ih.trans
    apply h
    · rw [projection_shift,show projection n (times (j*k : Nat) X) = _ from projection_sc _ _ _,
        orth,Int.mul_zero,Int.add_zero]
      exact small
    · rw [projection_shift,show projection X (times (j*k : Nat) X) = _ from projection_sc _ _ _]
      have := Int.mul_nonneg (Int.natCast_nonneg (j*k)) (Int.le_of_lt (self_pos nx))
      omega

theorem Tail.agree (h : Tail u n X B T k) (period : k*(projection X X).natAbs ∣ P)
    (pos : 0 < k) (nx : X ≠ O) (det : determinant n X ≠ 0) (orth : projection n X = 0)
    (eq : projection n x = projection n y) (small : (projection n x).natAbs ≤ B)
    (high : T ≤ projection X x) (high' : T ≤ projection X y)
    (cong : Congruent P x y) : u x = u y := by
  rcases Int.le_total (projection X x) (projection X y) with l|l
  · obtain ⟨j,e⟩ := cong.step period pos nx det orth eq l
    exact e.symm ▸ h.many nx orth small high j
  · obtain ⟨j,e⟩ := cong.symm.step period pos nx det orth eq.symm l
    have cmp := h.many (x := y) nx orth (by rwa [← eq]) high' j
    rw [← e] at cmp
    exact cmp.symm

end Arena.Alt
