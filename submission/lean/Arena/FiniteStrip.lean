import Arena.FiniteShoot
import Arena.PointCoverStrip
import Arena.PointDecline
import Arena.PointZero

/-! A finite verification of two pumps and the intervening bounded
region. Every quantifier ranges over the physical lattice. A determinant
test guarantees that the two-coordinate boxes are bounded. -/

namespace Arena.Finite

open Alt Point

abbrev StripTimes := Nat × Nat × Nat × Nat × Nat

def stripMiddle (X Y : Site) (N R : Nat) : List Site :=
  (fortSquare ((radius X+radius Y)*(N+R))).filter
    (fun x => decide ((projection Y x).natAbs ≤ N ∧ (projection X x).natAbs ≤ R))

def stripEnd (X Y : Site) (N R : Nat) (v : Site) : List Site :=
  (fortSquare ((radius X+radius Y)*(N+R+(projection X v).natAbs))).filter
    (fun x => decide ((projection Y x).natAbs ≤ N ∧ R ≤ projection X x ∧
      projection X x ≤ R + projection X v))

def sweepTest (ns : List Site) (p q D : Nat) (c : Signed) (A : Region)
    (X Y : Site) (N R : Nat) (v : Site) (P : List Site) (i j : Nat) : Bool :=
  shootTest (Y::ns) p q (D+N+1) (clamped c Y N) A X (R,v,P,i,j) &&
    decide (projection Y v = 0) &&
    (stripEnd X Y N R v).all (fun x => decide (x ∈ P))

def stripTest (ns : List Site) (p q D : Nat) (c : Signed) (A : Region)
    (X Y : Site) (N R : Nat) (v w : Site) (P Q : List Site) (T : StripTimes) : Bool :=
  decide (determinant X Y ≠ 0) &&
    sweepTest ns p q D c A X Y N R v P T.1 T.2.1 &&
    sweepTest ns p q D c A (neg X) Y N R w Q T.2.2.1 T.2.2.2.1 &&
    fireAll (clamped c Y N) A (stripMiddle X Y N R) T.2.2.2.2

variable {ns : List Site} {p q D : Nat} {c : Signed} {A : Region}
  {X Y v w x : Site} {N R : Nat} {P Q : List Site}

theorem Uniform.clamped (h : Uniform ns p q D c) (Y : Site) (N : Nat) :
    Uniform (Y::ns) p q (D+N+1) (Point.clamped c Y N) := by
  intro x y same
  have inside := uniform_strip (M:=N) same (List.mem_cons_self (a:=Y)) (by omega)
  have old := h x y (same.weaken (fun _ hx => .tail _ hx) (by omega))
  simp only [Point.clamped,inside,old]

theorem stripMiddle_iff (det : determinant X Y ≠ 0) :
    x ∈ stripMiddle X Y N R ↔ (projection Y x).natAbs ≤ N ∧ (projection X x).natAbs ≤ R := by
  rw [stripMiddle,List.mem_filter,decide_eq_true_eq,and_iff_right_iff_imp]
  rintro ⟨hy,hx⟩
  have size := NearBox.radius_bound (K:=N+R) (x:=x) det ⟨by omega,by omega⟩
  exact (mem_fortSquare ..).mpr (by unfold radius at size ⊢; omega)

theorem stripEnd_iff (det : determinant X Y ≠ 0) :
    x ∈ stripEnd X Y N R v ↔ (projection Y x).natAbs ≤ N ∧ R ≤ projection X x ∧
      projection X x ≤ R + projection X v := by
  rw [stripEnd,List.mem_filter,decide_eq_true_eq,and_iff_right_iff_imp]
  rintro ⟨hy,hx,hx'⟩
  have size := NearBox.radius_bound (K:=N+R+(projection X v).natAbs) (x:=x) det
    ⟨by omega,by omega⟩
  exact (mem_fortSquare ..).mpr (by unfold radius at size ⊢; omega)

theorem sweepTest_iff (hp : 0 < p) (hq : 0 < q) (hc : Uniform ns p q D c)
    (det : determinant X Y ≠ 0) :
    Sweeps c (fun x => A x = true) X Y N R v P ↔
      ∃ i j, sweepTest ns p q D c A X Y N R v P i j = true := by
  have h := hc.clamped Y N
  have cover :
      ((stripEnd X Y N R v).all (fun x => decide (x ∈ P)) = true) ↔
        ∀ x, (projection Y x).natAbs ≤ N → R ≤ projection X x →
          projection X x ≤ R + projection X v → x ∈ P := by
    simp only [List.all_eq_true,decide_eq_true_eq,stripEnd_iff det,and_imp]
  simp only [sweepTest,shootTest,Bool.and_eq_true,cover,decide_eq_true_eq,periodTest_iff hp hq h]
  constructor
  · intro s
    obtain ⟨i,j,hi⟩ := (pumpTest_iff s.pump.period).mp s.pump
    exact ⟨i,j,⟨⟨s.pump.period,hi⟩,s.fixY⟩,s.cover⟩
  · rintro ⟨i,j,⟨⟨per,yes⟩,fix⟩,all⟩
    exact ⟨(pumpTest_iff per).mpr ⟨i,j,yes⟩,fix,all⟩

theorem stripTest_iff (hp : 0 < p) (hq : 0 < q) (hc : Uniform ns p q D c) :
    CoverStrip c (fun x => A x = true) X Y N R v w P Q ↔
      ∃ T, stripTest ns p q D c A X Y N R v w P Q T = true := by
  have middle (det : determinant X Y ≠ 0) :
      (∀ x, (projection Y x).natAbs ≤ N → (projection X x).natAbs ≤ R →
        Fire (clamped c Y N) (fun y => A y = true) x) ↔
      ∃ t, fireAll (clamped c Y N) A (stripMiddle X Y N R) t = true := by
    simp only [← fireAll_iff,stripMiddle_iff det,and_imp]
  simp only [stripTest,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · intro cov
    obtain ⟨i,j,hi⟩ := (sweepTest_iff hp hq hc cov.det).mp cov.right
    obtain ⟨k,l,hk⟩ := (sweepTest_iff hp hq hc (neg_swap cov.det)).mp cov.left
    obtain ⟨m,hm⟩ := (middle cov.det).mp cov.middle
    exact ⟨(i,j,k,l,m),⟨⟨cov.det,hi⟩,hk⟩,hm⟩
  · rintro ⟨T,⟨⟨det,first⟩,second⟩,mid⟩
    exact ⟨det,(sweepTest_iff hp hq hc det).mpr ⟨_,_,first⟩,
      (sweepTest_iff hp hq hc (neg_swap det)).mpr ⟨_,_,second⟩,(middle det).mpr ⟨_,mid⟩⟩

end Arena.Finite
