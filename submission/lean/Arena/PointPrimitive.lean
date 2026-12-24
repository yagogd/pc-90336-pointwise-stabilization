import Arena.TiltBand

/-!
A short unimodular frame in the rectangular period index lattice.
Minimizing the positive pairing constructs the primitive normal and a
single Euclidean remainder bounds the complementary vector.
-/
namespace Arena.Point

open Arena.Slope

variable {v t s : Site} {a : Int}

theorem bezout_pairing (ne : v ≠ O) :
    ∃ s, 0 < dot v s ∧ ∀ x, dot v x = dot v s * (dot v x / dot v s) := by
  obtain ⟨y,pos⟩ := exists_positive ne
  obtain ⟨s,hs,minimal⟩ := min_at (fun u => 0 < dot v u) (fun u => (dot v u).toNat) y pos
  refine ⟨s,hs,?_⟩
  intro x
  let z := vec (times (dot v x / dot v s) s) x
  have div := Int.emod_add_mul_ediv (dot v x) (dot v s)
  have e : dot v z = dot v x % dot v s := by
    rw [show z = _ from rfl, dot_vec,dot_times,Int.mul_comm _ (dot v s)]
    omega
  have := Int.emod_nonneg (dot v x) (Int.ne_of_gt hs)
  have := Int.emod_lt_of_pos (dot v x) hs
  by_cases positive : 0 < dot v z
  · have := minimal z positive
    omega
  · omega

theorem times_size (a : Int) (v : Site) :
    radius (times a v) = a.natAbs * radius v := by
  simp only [radius,times,Int.natAbs_mul,Nat.mul_add]

theorem normal_size (t : Site) : radius (Slope.normal t) = radius t := by
  simp [Slope.normal,radius,Nat.add_comm]

theorem scale_lower (ha : 0 < a) (v : Site) : radius v ≤ radius (times a v) := by
  rw [times_size]
  have e := Nat.mul_le_mul_right (radius v) (show 1 ≤ a.natAbs by omega)
  simpa only [Nat.one_mul] using e

theorem short_complement (unimod : determinant t s = 1) :
    ∃ r, determinant t r = 1 ∧ radius r ≤ radius t + 1 := by
  by_cases zero : t.1 = 0
  · have e : -(t.2*s.1) = 1 := by simpa only [determinant,zero,Int.zero_mul,
      Int.zero_sub] using unimod
    have bound := congrArg Int.natAbs e
    rw [Int.natAbs_neg,Int.natAbs_mul] at bound
    have pos : 1 ≤ t.2.natAbs := by
      by_cases a : t.2 = 0
      · simp [a] at e
      · omega
    have le := Nat.mul_le_mul_right s.1.natAbs pos
    rw [Nat.one_mul] at le
    exact ⟨(s.1,0),by simp [determinant,e],by simp only [radius]; omega⟩
  let r := vec (times (s.1/t.1) t) s
  have ori : determinant t r = 1 := by
    have e : determinant t r = determinant t s := by
      simp only [determinant,r,vec,times]
      grind
    exact e.trans unimod
  have small : r.1.natAbs ≤ t.1.natAbs := by
    have rem := Int.emod_add_mul_ediv s.1 t.1
    have := Int.emod_nonneg s.1 zero
    have := Int.emod_lt s.1 zero
    simp only [r,vec,times,Int.mul_comm (s.1/t.1)]
    omega
  have e : t.1*r.2 = t.2*r.1 + 1 := by unfold determinant at ori; omega
  have cmp : t.1.natAbs * r.2.natAbs ≤ t.1.natAbs * (t.2.natAbs+1) := by
    rw [← Int.natAbs_mul,e,Nat.mul_succ]
    have h := Int.natAbs_add_le (t.2*r.1) 1
    rw [Int.natAbs_mul] at h
    have g := Nat.mul_le_mul_left t.2.natAbs small
    rw [Nat.mul_comm t.2.natAbs t.1.natAbs] at g
    omega
  have := Nat.le_of_mul_le_mul_left cmp (show 0 < t.1.natAbs by omega)
  exact ⟨r,ori,by unfold radius; omega⟩

/-- All sizes are in index coordinates, before multiplication by the
periods p and q. -/
theorem primitive_normal (ne : v ≠ O) :
    ∃ t s a, 0 < a ∧ v = times a (Slope.normal t) ∧ determinant t s = 1 ∧
      radius t ≤ radius v ∧ radius s ≤ radius t + 1 := by
  obtain ⟨r,pos,div⟩ := bezout_pairing ne
  let a := dot v r
  let t : Site := (v.2/a,-(v.1/a))
  have eq : v = times a (Slope.normal t) := by
    have e := div (1,0)
    have d := div (0,1)
    apply Prod.ext
    · simpa only [times,Slope.normal,t,Int.neg_neg,a,dot,Int.mul_one,Int.mul_zero,
        Int.add_zero] using e
    · simpa only [times,Slope.normal,t,a,dot,Int.mul_one,Int.mul_zero,Int.zero_add] using d
  have un : determinant t r = 1 := by
    apply Int.eq_of_mul_eq_mul_left (Int.ne_of_gt pos)
    change a*determinant t r = a*1
    rw [← normal_dot,← dot_left,← eq,Int.mul_one]
  obtain ⟨s,det,bs⟩ := short_complement un
  have bt : radius t ≤ radius v := by
    have e := scale_lower pos (Slope.normal t)
    rw [normal_size,← eq] at e
    exact e
  exact ⟨t,s,a,pos,eq,det,bt,bs⟩

end Arena.Point
