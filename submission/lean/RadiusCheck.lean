import Arena
namespace Arena.Bank
/-- Compare two auxiliary polynomial boxes. This test checks their arithmetic
relation only. The radius of the geometric search is articleRadius below. -/
def manuscriptRadius (a : Input) : Nat :=
  let s := size a * size a
  let j := 100 * (s*s)
  let w := 4*j+1
  6*s*w*j+w+1
theorem radius_compatible (a : Input) : manuscriptRadius a ≤ bound a := by
  let s := size a * size a
  let j := 100 * (s*s)
  let w := 4*j+1
  have pos : 0 < size a := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have ps : 0 < s := Nat.mul_pos pos pos
  have pj : 0 < j := Nat.mul_pos (by decide) (Nat.mul_pos ps ps)
  have pw : 0 < w := Nat.succ_pos _
  have small : w ≤ s*(j*w) := by
    rw [← Nat.mul_assoc]
    exact Nat.le_mul_of_pos_left w (Nat.mul_pos ps pj)
  have jq : j ≤ q0 a := Nat.mul_le_mul_right (s*s) (by decide : 100 ≤ 300)
  have wq : w ≤ 8*q0 a + 3*size a + 1 := by unfold w; omega
  have aux := Nat.mul_le_mul_left s (Nat.mul_le_mul jq wq)
  change 6*s*w*j+w+1 ≤ 12*s*q0 a*(8*q0 a + 3*size a + 1)
  rw [Nat.mul_assoc (6*s) w j, Nat.mul_comm w j, Nat.mul_assoc 6,
    Nat.mul_assoc (12*s), Nat.mul_assoc 12]
  omega
#print axioms radius_compatible
end Arena.Bank

namespace Arena.Slope

/-- The actual radius R* for the search over linked increments. -/
def articleRadius (p q : Nat) :=
  let L := 2*p*q
  let C := 3*(p+q)
  let H := (L+1)*C
  let J := 4*H*L*(H+1)+1
  let U := (2*L+C+2)*J+C
  let X := U+2*L*U*J
  2*(X+H)

theorem articleRadius_eq (p q : Nat) : articleRadius p q = budgetRadius p q := by
  have prec (L C : Nat) : Alt.Radius.precision L C =
      4*((L+1)*C)*L*((L+1)*C+1)+1 := by
    unfold Alt.Radius.precision
    simp only [Nat.add_mul,Nat.one_mul,show (4:Nat) = 2*2 from rfl]
    ac_rfl
  have small : smallBox p q = (radial p q+1)*span p q := by
    rw [smallBox,Nat.add_mul,Nat.one_mul]
  simp only [articleRadius,budgetRadius,boxRadius,small,Alt.Radius.bound,
    Alt.Radius.reach,prec,radial,span,Nat.mul_assoc]

#print axioms articleRadius_eq

end Arena.Slope
