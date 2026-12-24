import Arena.AltRadiusCore

/-! Explicit nonnegative barycentric coordinates for L times the selected
integer direction in the triangle with vertices 0, x and z. -/
namespace Arena.Alt.Radius
open Arena.Slope

private theorem angular {D H X Q J L : Int}
    (hh : 0 ≤ H) (hq : 0 ≤ Q) (large : 2*H*(2*L*(H+1)) < J)
    (wide : X ≤ 2*H*D) (tiny : J*Q < X) : 2*L*(H+1)*Q < D := by
  have b := Int.mul_le_mul_of_nonneg_right (Int.le_of_lt large) hq
  rw [Int.mul_assoc (2*H)] at b
  apply Int.lt_of_not_ge
  intro neg
  have := Int.mul_le_mul_of_nonneg_left neg (by omega : 0 ≤ 2*H)
  omega

private theorem weights {X m Z L H Q D T : Int}
    (hx : 0 < X) (hm : 0 < m) (hd : 0 < D) (hq : 0 ≤ Q) (hl : 0 < L)
    (hh : 0 ≤ H) (hz : -H ≤ Z ∧ Z ≤ H) (id : X*T = m*D - Z*Q)
    (long : 2*L*m ≤ X) (thin : 2*L*(H+1)*Q < D) :
    0 ≤ L*T ∧ L*T+L*Q ≤ D := by
  have hx' : 1 ≤ X := hx
  have hl' : 1 ≤ 2*L := by omega
  have hn := Int.le_of_lt hx
  have hln : 0 ≤ 2*L := by omega
  constructor
  · have a := Int.mul_le_mul_of_nonneg_right hl' (show 0 ≤ H+1 by omega)
    rw [Int.one_mul] at a
    have := Int.mul_le_mul_of_nonneg_right (show Z ≤ 2*L*(H+1) by omega) hq
    have b := Int.mul_le_mul_of_nonneg_right (show 1 ≤ m from hm) (Int.le_of_lt hd)
    rw [Int.one_mul] at b
    have nonneg : 0 ≤ T := Int.le_of_mul_le_mul_left (a:=X) (by omega) hx
    exact Int.mul_nonneg (Int.le_of_lt hl) nonneg
  have a := Int.mul_le_mul_of_nonneg_right hx' hh
  rw [Int.one_mul] at a
  have b := Int.mul_le_mul_of_nonneg_right (show -Z ≤ X*H by omega) hq
  rw [Int.neg_mul] at b
  have t := Int.mul_le_mul_of_nonneg_left (show X*T ≤ m*D + X*H*Q by omega) hln
  have ub := Int.mul_le_mul_of_nonneg_right long (Int.le_of_lt hd)
  have vb := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt thin) hn
  have eq : X*(2*(L*T+L*Q)) =
      2*L*(X*T) - 2*L*(m*D+X*H*Q) + 2*L*m*D + X*(2*L*(H+1)*Q) := by grind
  have total : X*(2*(L*T+L*Q)) ≤ X*(2*D) := by
    rw [eq,show X*(2*D) = 2*(X*D) by grind]
    omega
  have := Int.le_of_mul_le_mul_left total hx
  omega

variable {A : Site → Prop} {Pair : Site → Site → Prop} {L C : Nat}
  {x z u : Site} {s : Int}

theorem precision_cast (L C : Nat) :
    let H : Int := ↑(L*C+C)
    2*H*(2*(L:Int)*(H+1)) < ↑(precision L C) := by
  let H : Nat := L*C+C
  have eq : (precision L C:Int) = 2*(H:Int)*(2*(L:Int)*(↑H+1))+1 := by
    simp only [precision,H,Int.natCast_add,Int.natCast_mul,Int.natCast_one]
    rfl
  change 2*(H:Int)*(2*(L:Int)*(↑H+1)) < _
  rw [eq]
  omega

private theorem det_relation (x z u : Site) (s : Int) :
    x.1*(s*determinant u z) =
      u.1*(s*determinant x z) - z.1*(s*determinant x u) := by
  simp only [determinant]
  grind

private theorem combination (x z u : Site) (s L : Int) :
    shift (times (L*(s*determinant u z)) x) (times (L*(s*determinant x u)) z) =
      times (s*determinant x z) (times L u) := by
  apply Prod.ext <;> simp only [shift,times,determinant] <;> grind

theorem Data.hull (g : Data A Pair L C)
    (hx : A x) (hz : A z) (box : Within z (L*C+C))
    (hX : 0 < x.1) (hm : 0 < u.1) (hd : 0 < s*determinant x z)
    (wide : x.1 ≤ (2*((L*C+C:Nat):Int))*(s*determinant x z))
    (hq : 0 ≤ s*determinant x u)
    (tiny : (precision L C:Int)*(s*determinant x u) < x.1)
    (long : 2*(L:Int)*u.1 ≤ x.1) : False := by
  have hL : 0 < (L:Int) := by have := g.hL; omega
  have hH := Int.natCast_nonneg (L*C+C)
  have thin := angular hH hq (precision_cast L C) wide tiny
  obtain ⟨ha,le⟩ := weights hX hm hd hq hL hH
    (by have := box.1; omega) (det_relation x z u s) long thin
  have ne : u ≠ O := by intro e; rw [e] at hm; exact Int.lt_irrefl _ hm
  exact g.avoid hx hz ne ha (Int.mul_nonneg (Int.le_of_lt hL) hq) le hd
    (combination x z u s L)

end Arena.Alt.Radius
