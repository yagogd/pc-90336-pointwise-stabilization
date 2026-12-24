import Arena.AltRadiusGap

/-! A one-dimensional pigeonhole approximation with prescribed side.
The elementary gap estimate controls the denominator after changing side. -/
namespace Arena.Alt.Radius
open Arena.Slope

variable {A : Site → Prop} {Pair : Site → Site → Prop} {L C : Nat}
  {x u : Site} {s : Int}

theorem precision_pos (L C : Nat) : 0 < precision L C := Nat.succ_pos _
theorem reach_pos (L C : Nat) : 0 < reach L C :=
  Nat.lt_of_lt_of_le (Nat.mul_pos (by omega) (precision_pos L C)) (Nat.le_add_right _ _)

private theorem pigeon {J : Nat} (hJ : 0 < J) (hx : 0 < x.1) :
    ∃ u : Site, 0 < u.1 ∧ u.1 ≤ (J:Int) ∧ (J:Int)*↑(determinant x u).natAbs < x.1 := by
  obtain ⟨m,n,hm,bnd,near⟩ := approximate [()] (fun _ => x.2) hx hJ
  have hh := near () (by simp)
  simp only [List.length_cons,List.length_nil,Nat.zero_add,Nat.pow_one] at bnd
  refine ⟨(m,n ()),hm,bnd,?_⟩
  have s : determinant x (m,n ()) = x.1*n ()-m*x.2 := by
    rw [determinant]; simp only; rw [Int.mul_comm x.2]
  rw [s]
  unfold Near at hh
  by_cases sign : 0 ≤ x.1*n ()-m*x.2
  · rw [show ((x.1*n ()-m*x.2).natAbs:Int) = x.1*n ()-m*x.2 by omega]
    exact hh.2
  rw [show ((x.1*n ()-m*x.2).natAbs:Int) = -(x.1*n ()-m*x.2) by omega,Int.mul_neg]
  omega

private theorem flip_side {J R : Int} (hJ : 0 < J) (hs : s = 1 ∨ s = -1)
    (hu : 0 < u.1) (le : u.1 ≤ J)
    (tiny : J*↑(determinant x u).natAbs < x.1)
    (gap : x.1 ≤ ↑(determinant x u).natAbs*R) (wrong : s*determinant x u < 0) :
    ∃ v : Site, 0 < v.1 ∧ v.1 ≤ R*J ∧ 0 ≤ s*determinant x v ∧
      J*(s*determinant x v) < x.1 := by
  let d : Int := (determinant x u).natAbs
  have eq : s*determinant x u = -d := by
    unfold d
    rcases hs with rfl|rfl <;> omega
  have hd : 0 < d := by omega
  have hD : d < x.1 := by
    have := Int.mul_le_mul_of_nonneg_right (show 1 ≤ J by omega) (Int.le_of_lt hd)
    rw [Int.one_mul] at this
    exact Int.lt_of_le_of_lt this tiny
  let r := x.1/d
  have hr : 0 < r := (Int.le_ediv_iff_mul_le hd).mpr (show 1*d ≤ x.1 by omega)
  have rem : x.1 % d + d*r = x.1 := Int.emod_add_mul_ediv _ _
  have nrem := Int.emod_nonneg x.1 (Int.ne_of_gt hd)
  have srem := Int.emod_lt_of_pos x.1 hd
  have hr' : r ≤ R := by
    have low : x.1 ≤ d*R := gap
    apply Int.le_of_mul_le_mul_left (a:=d) _ hd
    omega
  let v : Site := (r*u.1,r*u.2+s)
  have new : s*determinant x v = x.1%d := by
    have e : s*determinant x v = x.1+r*(s*determinant x u) := by
      rcases hs with rfl|rfl <;> simp only [v,determinant] <;> grind
    rw [e,eq,Int.mul_neg,Int.mul_comm r d]
    omega
  have v1 : v.1 ≤ R*J :=
    Int.le_trans (Int.mul_le_mul_of_nonneg_left le (Int.le_of_lt hr))
      (Int.mul_le_mul_of_nonneg_right hr' (Int.le_of_lt hJ))
  refine ⟨v,Int.mul_pos hr hu,v1,by rwa [new],?_⟩
  rw [new]
  exact Int.lt_of_le_of_lt
    (Int.mul_le_mul_of_nonneg_left (Int.le_of_lt srem) (Int.le_of_lt hJ)) tiny

theorem Data.approx (g : Data A Pair L C) (hx : A x)
    (big : (reach L C:Int) < x.1) (hs : s = 1 ∨ s = -1) :
    ∃ u : Site, 0 < u.1 ∧ u.1 ≤ (reach L C:Int)*precision L C ∧
      0 ≤ s*determinant x u ∧ (precision L C:Int)*(s*determinant x u) < x.1 := by
  have hJ := precision_pos L C
  have hR := reach_pos L C
  have hX : 0 < x.1 := by omega
  obtain ⟨u,hu,le,tiny⟩ := pigeon hJ hX
  by_cases side : 0 ≤ s*determinant x u
  · have eq : s*determinant x u = ((determinant x u).natAbs:Int) := by
      rcases hs with rfl|rfl <;> omega
    have h := Int.mul_le_mul_of_nonneg_right (show (1:Int) ≤ reach L C by omega)
      (Int.natCast_nonneg (precision L C))
    rw [Int.one_mul] at h
    exact ⟨u,hu,Int.le_trans le h,side,by rwa [eq]⟩
  have bound := band_mono L C le
  rw [band_reach] at bound
  have gap := g.gap hx hu (Int.lt_of_le_of_lt bound big)
  have gap' := Int.le_trans gap (Int.mul_le_mul_of_nonneg_left bound
    (Int.natCast_nonneg (determinant x u).natAbs))
  exact flip_side (by omega) hs hu le tiny gap' (by omega)

end Arena.Alt.Radius
