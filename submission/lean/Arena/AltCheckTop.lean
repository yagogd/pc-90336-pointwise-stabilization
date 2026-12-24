import Arena.TiltTop
import Arena.FiniteRates

/-! Any true upper cylinder rate occurs in the finite rate list up to
equality of fractions. An integral upper endpoint is attained by an
affine band profile on the original rectangular lattice. -/
namespace Arena.Slope

variable {b : Field} {p q D R : Nat} {t s : Site} {n k m d a : Int}

theorem TopRate.markEquiv (top : TopRate b p q t n k) (fr : Frame p q t s)
    (hb : Stable b) (per : Axial b p q) (grad : GradientBound b D) (hn : 0 < n) :
    ∃ m d l F, Mark b p q t m d l F ∧ m*k = n*d := by
  have zero : Pass b p q t 0 1 := by
    apply Classical.byContradiction
    intro no
    have e : EndRate b p q t 0 1 := ⟨by decide,by decide,attain_zero hb p q t 1,no⟩
    have := (e.top fr per grad).2.2.2 n k top.2.1 top.2.2.1
    omega
  obtain ⟨a,c,l,F,mc,_⟩ := zero.mark fr hb (by decide) (by decide) (attain_zero hb p q t 1)
  obtain ⟨m,d,ll,H,mk,high⟩ := marks_top (t:=t) fr.hp fr.hq grad ⟨a,c,l,F,mc⟩
  have atn := mk.attain fr.hp fr.hq
  have e : EndRate b p q t m d := by
    refine ⟨mk.nonneg,mk.pos,atn,?_⟩
    intro pass
    obtain ⟨a',c',l',w,u,gt⟩ := pass.mark fr hb mk.pos mk.nonneg atn
    exact Int.not_le_of_gt gt (high _ _ _ _ u)
  exact ⟨m,d,ll,H,mk,Int.le_antisymm (top.2.2.2 m d mk.pos atn)
    ((e.top fr per grad).2.2.2 n k top.2.1 top.2.2.1)⟩

theorem TopRate.integer_band (top : TopRate b p q t n k) (fr : Frame p q t s)
    (hb : Stable b) (per : Axial b p q) (grad : GradientBound b D) (eq : n = k*a) :
    ∃ h, Affine p q (times a (normal t)) h ∧ Band b p q t h := by
  by_cases hn : n = 0
  · have := Int.mul_eq_zero.mp (eq.symm.trans hn)
    have ha := this.resolve_left (Int.ne_of_gt top.2.1)
    refine ⟨fun _ => 0,?_,band_constant hb p q t 0⟩
    intro x i; rw [ha,times_zero,dot_symm,dot_zero,Int.add_zero]
  have nn : 0 < n := by have := top.1; omega
  obtain ⟨m,d,l,F,mk,same⟩ := top.markEquiv fr hb per grad nn
  have em : m = d*a := by
    apply Int.eq_of_mul_eq_mul_left (Int.ne_of_gt top.2.1)
    rw [Int.mul_comm k m,same,eq]
    grind
  have af := mk.aff
  rw [em,show times (d*a) (normal t) = times d (times a (normal t)) by
    simp [times,Int.mul_assoc]] at af
  exact ⟨_,af.floor mk.pos,mk.band⟩

theorem TopRate.same (top : TopRate b p q t n k) (hm : 0 ≤ m) (hd : 0 < d)
    (eq : m*k = n*d) : TopRate b p q t m d := by
  have hk := top.2.1
  refine ⟨hm,hd,?_,?_⟩
  · obtain ⟨f,bf,rf⟩ := top.2.2.1
    obtain ⟨B,hB⟩ := rf.rescale d
    refine ⟨f,bf,B,?_⟩
    intro x
    have small := hB x
    dsimp only at small ⊢
    rw [Int.mul_comm d n,←eq,Int.mul_comm m k,Int.mul_comm d k,Int.mul_assoc,
      Int.mul_assoc,←Int.mul_sub,Int.natAbs_mul] at small
    have := Nat.mul_le_mul_right (d*f x-m*level p q t x).natAbs
      (show 1 ≤ k.natAbs by omega)
    rw [Nat.one_mul] at this
    exact Nat.le_trans this small
  intro u l hl att
  have h := Int.mul_le_mul_of_nonneg_left (top.2.2.2 u l hl att) (Int.le_of_lt hd)
  apply Int.le_of_mul_le_mul_left _ hk
  rw [show k*(u*d) = d*(u*k) by grind,←Int.mul_assoc k m,Int.mul_comm k m,eq,
    show n*d*l = d*(n*l) by grind]
  exact h

theorem TopRate.listed (top : TopRate b p q t n k) (fr : Frame p q t s)
    (hb : Stable b) (per : Axial b p q) (grad : GradientBound b D)
    (bound : n ≤ k*R) :
    ∃ r ∈ Finite.rateList p q t R, r.1*k = n*r.2 ∧ ¬ Pass b p q t r.1 r.2 := by
  have hk := top.2.1
  have hit : ∃ r ∈ Finite.rateList p q t R, r.1*k = n*r.2 := by
    by_cases hn : n = 0
    · exact ⟨(0,1),Finite.rateList_zero p q t R,by simp [hn]⟩
    obtain ⟨m,d,l,F,mk,eq⟩ := top.markEquiv fr hb per grad (by have := top.1; omega)
    have h : m ≤ d*R := by
      have := Int.mul_le_mul_of_nonneg_right bound (Int.le_of_lt mk.pos)
      apply Int.le_of_mul_le_mul_left _ hk
      rw [Int.mul_comm k m,eq,show k*(d*R) = k*R*d by grind]
      exact this
    obtain ⟨r,mem,same,_⟩ := Finite.rateList_mark fr.hp fr.hq mk h
    refine ⟨r,mem,?_⟩
    apply Int.eq_of_mul_eq_mul_left (Int.ne_of_gt mk.pos)
    rw [←Int.mul_assoc,Int.mul_comm d r.1,same,show m*r.2*k = (m*k)*r.2 by grind,eq]
    grind
  obtain ⟨r,mem,eq⟩ := hit
  obtain ⟨hd,hm,_⟩ := Finite.rateList_bounds mem
  exact ⟨r,mem,eq,((top.same hm hd eq).stop hb fr.hp fr.hq).2.2.2⟩

end Arena.Slope
