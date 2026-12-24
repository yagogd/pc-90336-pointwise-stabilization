import Arena.PointStripShape

/-!
For any table constant on clipped signatures, a tangent period works
sufficiently far along a strip. This applies to every signed residual
of a shape, regardless of its values near the pins.
-/
namespace Arena.Point

open Arena.Slope

variable {b : Field} {p q k P Q D : Nat} {X Y z : Site}
    {H d : Signed} {V ns : List Site}

theorem uniform_shift (hp : 0 < P) (hq : 0 < Q) (hc : Finite.Uniform ns P Q D d)
    (det : determinant X Y ≠ 0) (N : Nat) : EndShift d X Y N := by
  obtain ⟨u,ux,uy⟩ := axis_dir det
  let v := times ((P:Int)*Q) u
  have rise : 0 < projection X v := by
    unfold v
    rw [projection_times]
    exact Int.mul_pos (Int.mul_pos (by omega) (by omega)) ux
  have flat : projection Y v = 0 := by
    unfold v
    rw [projection_times,uy,Int.mul_zero]
  let M := Alt.atlasSize ns
  let B := D + M * radius v + N
  let R := radius X * ((M + radius Y) * B) + 1
  refine ⟨R,v,rise,flat,?_⟩
  intro x narrow far
  apply Int.le_of_eq
  apply hc
  refine ⟨?_,?_,?_⟩
  · have eq : v.1 = (Q*u.1 : Int)*P := by simp only [v,times]; grind
    simp only [shift,eq,residue,Int.add_mul_emod_self_right]
  · have eq : v.2 = (P*u.2 : Int)*Q := by simp only [v,times]; grind
    simp only [shift,eq,residue,Int.add_mul_emod_self_right]
  · intro n hn
    rw [projection_shift]
    by_cases zero : projection n v = 0
    · rw [zero,Int.add_zero]
    have independent : determinant n Y ≠ 0 := by
      intro e
      have := Alt.parallel_cost (det_nz (det_swap det)) e v
      rw [flat,Int.natAbs_zero,Nat.mul_zero] at this
      omega
    have small : radius n ≤ M := Alt.atlasSize_le hn
    have big : B ≤ (projection n x).natAbs := by
      apply Nat.le_of_not_gt
      intro low
      have near : NearBox n Y B x := ⟨Nat.le_of_lt low,by unfold B; omega⟩
      have rad := Nat.le_trans (near.radius_bound independent)
        (Nat.mul_le_mul_right _ (Nat.add_le_add_right small (radius Y)))
      have cmp := Nat.le_trans (Finite.projection_size X x) (Nat.mul_le_mul_left _ rad)
      unfold R at far
      omega
    have jump := Nat.le_trans (Finite.projection_size n v) (Nat.mul_le_mul_right (radius v) small)
    unfold B at big
    unfold Alt.clip
    omega

theorem shape_shift (hp : 0 < p) (hq : 0 < q) (per : Axial b p q)
    (shape : Finite.Shape V k H) (det : determinant X Y ≠ 0) (N : Nat) :
    EndShift (res b H) X Y N := by
  obtain ⟨t,code⟩ := shape.encode
  obtain ⟨_,_,_,_,hk,_⟩ := shape
  rw [code]
  exact uniform_shift (Finite.shapeP_pos hp hk t) (Finite.shapeQ_pos hq hk t)
    (Finite.shapeRead_uniform hp hq hk per V t) det N

end Arena.Point
