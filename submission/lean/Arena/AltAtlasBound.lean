import Arena.AltAtlas
import Arena.PointDecline
import Arena.TiltGap

/-! Effective representatives for the clipped table. A point far from the
origin can have small projections only in one normal direction. Moving in
its kernel preserves every clipped coordinate and both residues. -/
namespace Arena.Alt
open Arena.Point

variable {ns : List Site} {P Q D M H : Nat} {x y z u n : Site}

theorem small_kernel (hm : 0 < M) (far : (M+M)*H < radius x) :
    ∃ u, u ≠ O ∧ radius u ≤ M ∧
      ∀ n : Site, radius n ≤ M → (projection n x).natAbs ≤ H → projection n u = 0 := by
  by_cases ex : ∃ n : Site, n ≠ O ∧ radius n ≤ M ∧ (projection n x).natAbs ≤ H
  · obtain ⟨m,ne,le,h⟩ := ex
    refine ⟨perp m,?_,?_,?_⟩
    · intro a
      exact ne (by
        have := congrArg Prod.fst a
        have := congrArg Prod.snd a
        apply Prod.ext <;> simp only [perp,O] at * <;> omega)
    · simp only [perp,radius,Int.natAbs_neg,Nat.add_comm] at *
      omega
    · intro n bn hn
      have e : determinant m n = 0 := by
        apply Classical.byContradiction
        intro bad
        have t := NearBox.radius_bound (K := H) (x := x) bad ⟨h,hn⟩
        exact (Nat.not_le_of_lt far) (Nat.le_trans t (Nat.mul_le_mul_right _ (Nat.add_le_add le bn)))
      rw [show projection n (perp m) = determinant m n by
        simp only [perp,projection,determinant]; grind]
      exact e
  · refine ⟨(1,0),by decide,hm,?_⟩
    intro n bn hn
    have e : n = O := Classical.byContradiction fun ne => ex ⟨n,ne,bn,hn⟩
    simp [e,projection,O]

private theorem general_shift {k : Int} (hk : k.natAbs = P*Q)
    (hu : radius u ≤ atlasSize ns)
    (null : ∀ n, radius n ≤ atlasSize ns → (projection n x).natAbs ≤ atlasSpan ns P Q D →
      projection n u = 0) : Same ns P Q D x (shift x (sc k u)) := by
  have ab : k = (P:Int)*Q ∨ k = -((P:Int)*Q) := by
    have h : (k.natAbs : Int) = (P:Int)*Q := by rw [hk,Int.natCast_mul]
    omega
  have rem (a d : Int) (P Q : Nat) (e : k = (P:Int)*Q ∨ k = -((P:Int)*Q)) :
      residue a P = residue (a + k*d) P := by
    rcases e with rfl|rfl
    · rw [show a + (P:Int)*Q*d = a + (d*Q)*P by grind]
      simp only [residue,Int.add_mul_emod_self_right]
    · rw [show a + -((P:Int)*Q)*d = a + ((-d)*Q)*P by grind]
      simp only [residue,Int.add_mul_emod_self_right]
  refine ⟨rem _ _ P Q ab,rem _ _ Q P (by rw [Int.mul_comm (Q:Int)]; exact ab),?_⟩
  intro n hn
  have bn := atlasSize_le hn
  rw [projection_shift]
  by_cases h : (projection n x).natAbs ≤ atlasSpan ns P Q D
  · rw [projection_sc,null n bn h,Int.mul_zero,Int.add_zero]
  · have size : radius (sc k u) ≤ P*Q*atlasSize ns := by
      change radius (Slope.times k u) ≤ _
      rw [Slope.radius_times,hk]
      exact Nat.mul_le_mul_left _ hu
    have cost : (projection n (sc k u)).natAbs ≤ atlasSize ns * (P*Q*atlasSize ns) :=
      Nat.le_trans (Slope.dot_radius n _) (Nat.mul_le_mul bn size)
    unfold atlasSpan at h
    unfold clip
    omega

private theorem abs_decrease (a b : Int) (ne : b ≠ 0) (small : b.natAbs ≤ a.natAbs) :
    (a+b).natAbs < a.natAbs ∨ (a + -b).natAbs < a.natAbs := by omega

theorem representative (ns : List Site) {P Q : Nat} (hP : 0 < P) (hQ : 0 < Q)
    (D : Nat) (x : Site) :
    ∃ y, radius y ≤ atlasBound ns P Q D ∧ Same ns P Q D x y := by
  obtain ⟨a,sa,ma⟩ := min_at (Same ns P Q D x) (fun z => z.1.natAbs) x (Same.refl ..)
  obtain ⟨y,⟨sy,ey⟩,my⟩ := min_at (fun z => Same ns P Q D x z ∧ z.1.natAbs = a.1.natAbs)
    (fun z => z.2.natAbs) a ⟨sa,rfl⟩
  refine ⟨y,?_,sy⟩
  apply Nat.le_of_not_gt
  intro far
  obtain ⟨u,ne,m,null⟩ := small_kernel (atlasSize_pos ns) far
  let k := (P:Int)*Q
  have hk : k.natAbs = P*Q := by simp [k,Int.natAbs_mul]
  have sp := sy.trans (general_shift hk m null)
  have sm := sy.trans (general_shift (show (-k).natAbs = P*Q by rw [Int.natAbs_neg,hk]) m null)
  have big : P*Q*atlasSize ns ≤ atlasSpan ns P Q D := by
    have := Nat.mul_le_mul_right (P*Q*atlasSize ns) (atlasSize_pos ns)
    rw [Nat.one_mul] at this
    unfold atlasSpan
    omega
  have hstep : radius (sc k u) ≤ atlasSpan ns P Q D := by
    change radius (Slope.times k u) ≤ _
    rw [Slope.radius_times,hk]
    exact Nat.le_trans (Nat.mul_le_mul_left _ m) big
  have hleft : (k*u.1).natAbs ≤ y.1.natAbs := by
    by_cases small : y.1.natAbs ≤ atlasSpan ns P Q D
    · have h := null (1,0) (atlasSize_pos ns) (by simpa [projection] using small)
      simp [projection] at h
      simp [h]
    · simp only [sc,radius] at hstep
      omega
  have hright : (k*u.2).natAbs ≤ y.2.natAbs := by
    by_cases small : y.2.natAbs ≤ atlasSpan ns P Q D
    · have h := null (0,1) (atlasSize_pos ns) (by simpa [projection] using small)
      simp [projection] at h
      simp [h]
    · simp only [sc,radius] at hstep
      omega
  have e : k*u.1 = 0 := by
    apply Classical.byContradiction
    intro nz
    have := ma _ sp
    have := ma _ sm
    have := abs_decrease _ _ nz hleft
    simp only [shift,sc,Int.neg_mul] at *
    omega
  have e' : k*u.2 = 0 := by
    apply Classical.byContradiction
    intro nz
    have := my _ ⟨sp,by simpa only [shift,sc,e,Int.add_zero] using ey⟩
    have := my _ ⟨sm,by simpa only [shift,sc,Int.neg_mul,e,Int.neg_zero,Int.add_zero] using ey⟩
    have := abs_decrease _ _ nz hright
    simp only [shift,sc,Int.neg_mul] at *
    omega
  have nk : k ≠ 0 := by have := Nat.mul_pos hP hQ; omega
  exact ne (Prod.ext ((Int.mul_eq_zero.mp e).resolve_left nk) ((Int.mul_eq_zero.mp e').resolve_left nk))

#print axioms representative

end Arena.Alt
