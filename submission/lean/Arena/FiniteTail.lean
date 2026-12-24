import Arena.FiniteLocalCut
import Arena.FinitePlaneEnds
import Arena.FiniteSeam

/-! Eventual periodicity of the correction on a half-strip. Use one
collar near the origin and another arbitrarily far away with the same
positive repeating displacement. Local surgery then applies on a finite
slab containing any prescribed site beyond the first collar. -/

namespace Arena.Finite

open Slope Alt

variable {b a : Field} {xs : List (Site × Nat)} {h u : Signed}
  {V ns : List Site} {p q k P B C : Nat} {n X x y : Site}

theorem bias_same (small : ∀ x, (u x).natAbs ≤ C) :
    bias C u x = bias C u y ↔ u x = u y := by
  have := small x
  have := small y
  unfold bias
  omega

theorem period_multiple_of_axial (per : Axial b p q) (X : Site)
    {r : Nat} (div : p*q ∣ r) : Period b (times r X) := by
  obtain ⟨j,rfl⟩ := div
  have e : times (p*q*j : Nat) X =
      (((j:Int)*q*X.1)*p,((j:Int)*p*X.2)*q) := by
    apply Prod.ext <;> simp only [times,Int.natCast_mul] <;> grind
  rw [e]
  exact per.period _ _

theorem PinnedEnvelope.tail (env : PinnedEnvelope b (sources xs) a h)
    (hp : 0 < p) (hq : 0 < q) (per : Axial b p q)
    (hk : 0 < k) (hP : 0 < P) (thin : ThinList ns)
    (ch : Chambers ns B P (fun x => h x - plane V k x))
    (bound : ∀ x, (h x - plane V k x).natAbs ≤ C)
    (nx : X ≠ O) (ne : n ≠ O) (orth : projection n X = 0)
    (det : determinant n X ≠ 0) :
    ∃ T r : Nat, 0 < r ∧ Tail (bias C (fun x => h x - plane V k x)) n X B T r := by
  let corr := fun x => h x - plane V k x
  let u := bias C corr
  have enc (x y : Site) : u x = u y ↔ corr x = corr y := bias_same bound
  have small (x : Site) : u x ≤ 2*C := by
    have := bound x; unfold u bias corr; omega
  obtain ⟨W,R,hW,side⟩ := ch.sides thin n X nx orth
  have many := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hp hq) hP) hk
  obtain ⟨r,hr,div,repeatAt⟩ := seams_unbounded small nx orth det many (W+radius n)
  have first := Nat.dvd_trans (Nat.dvd_mul_right (p*q*P) k) div
  have deep := Nat.dvd_trans (Nat.dvd_mul_left P (p*q)) first
  have pd := period_multiple_of_axial per X (Nat.dvd_trans (Nat.dvd_mul_right _ _) first)
  obtain ⟨j,step⟩ := Nat.dvd_trans (Nat.dvd_mul_left k (p*q*P)) div
  have inc : 0 ≤ projection X (times r X) := by
    change 0 ≤ dot X _
    rw [dot_times]
    exact Int.mul_nonneg (Int.natCast_nonneg r) (Int.le_of_lt (Point.self_pos nx))
  obtain ⟨L,hl⟩ := Point.bound_list (fun x => (projection X x).natAbs) (sources xs)
  let start := tailStart V X (W+radius n)
  obtain ⟨A,high,lo⟩ := repeatAt (R+L+start+radius X+1)
  have clear (z : Site) (hz : A ≤ projection X z) : z ∉ sources xs := by
    intro hz'
    have := hl z hz'
    omega
  let diff := (j:Int)*support V X
  have rise (z : Site) (lat : (projection n z).natAbs ≤ W+radius n)
      (above : A - radius X ≤ projection X z) :
      plane V k (shift z (times r X)) = plane V k z + diff := by
    rw [step]
    exact plane_move hk nx ne orth lat (by change (start:Int) ≤ _; omega) j
  refine ⟨A.toNat,r,hr,?_⟩
  intro x narrow ahead
  obtain ⟨B',hb,hi⟩ := repeatAt (projection X x).natAbs
  have box : Slab n X W A B' x := ⟨by omega,by omega,by omega⟩
  have equality : h (shift x (times r X)) = h x + diff := by
    apply env.cut pd (Slab.bounded det) _ _ box
    · intro z hz
      have := hz.2.1
      exact ⟨clear z this,clear _ (by rw [projection_shift]; omega)⟩
    · intro z y e hz hy
      obtain ⟨lat,above,whereAt⟩ := Slab.edge e hz hy
      have move := rise y lat above
      have same : corr y = corr (shift y (times r X)) := by
        rcases whereAt with col|first|last
        · exact side y (by omega) col r deep
        · exact (enc _ _).mp (lo y lat first)
        · exact (enc _ _).mp (hi y lat last)
      unfold corr at same
      omega
  have eq := rise x (by omega) (by omega)
  apply (enc _ _).mpr
  unfold corr
  omega

end Arena.Finite
