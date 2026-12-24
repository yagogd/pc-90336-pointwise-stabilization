import Arena.FiniteTail

/-! Synchronizing the two ends of each strip and the chamber period
gives a single rectangular atlas for the bounded correction. No effective
bound on the start of tail periodicity is required for the existential
certificate. -/

namespace Arena.Finite

open Slope Alt

variable {b a u : Field} {xs : List (Site × Nat)} {h : Signed}
  {V ns : List Site} {p q k P B C : Nat} {n : Site}

theorem stripLaw_of_tails (ne : n ≠ O)
    (ends : ∀ X, X ≠ O → projection n X = 0 → determinant n X ≠ 0 →
      ∃ T r : Nat, 0 < r ∧ Tail u n X B T r) :
    ∃ D r : Nat, 0 < r ∧ StripLaw u n B D r := by
  let X := Point.perp n
  have orth : projection n X = 0 := by simp only [X,projection,Point.perp]; grind
  have nx : X ≠ O := by
    intro e
    have := congrArg Prod.fst e
    have := congrArg Prod.snd e
    apply ne
    apply Prod.ext <;> simp only [O,X,Point.perp] at * <;> omega
  have det : determinant n X ≠ 0 := by
    have e : determinant n X = projection n n := by
      simp only [X,projection,Point.perp,determinant]; grind
    rw [e]
    exact Int.ne_of_gt (Point.self_pos ne)
  have dn := Point.det_swap (Point.neg_swap (Point.det_swap det))
  have no : projection n (Point.neg X) = 0 := by
    simp only [projection,Point.neg,Int.mul_neg] at orth ⊢; omega
  obtain ⟨A,i,pi,up⟩ := ends X nx orth det
  obtain ⟨D,j,pj,down⟩ := ends _ (Point.neg_ne nx) no dn
  let l := i*(projection X X).natAbs
  let r := j*(projection (Point.neg X) (Point.neg X)).natAbs
  have pl : 0 < l := Nat.mul_pos pi (by have := Point.self_pos nx; omega)
  have pr : 0 < r := Nat.mul_pos pj (by have := Point.self_pos (Point.neg_ne nx); omega)
  refine ⟨A+D+1,l*r,Nat.mul_pos pl pr,?_⟩
  intro L le M div x y cong eq small same
  change clip L (projection X x) = clip L (projection X y) at same
  by_cases close : (projection X x).natAbs < L
  · rw [projection_injective det eq (clip_small same close)]
  rcases clip_aligned same (by omega) (Nat.le_refl L) (by omega) with ahead|behind
  · have d : l ∣ M := Nat.dvd_trans (Nat.dvd_mul_right l r) div
    exact up.agree d pi nx det orth eq small (by omega) (by omega) cong
  · have d : r ∣ M := Nat.dvd_trans (Nat.dvd_mul_left r l) div
    exact down.agree d pj (Point.neg_ne nx) dn no eq small (by rw [Point.projection_neg]; omega)
      (by rw [Point.projection_neg]; omega) cong

theorem PinnedEnvelope.shape (env : PinnedEnvelope b (sources xs) a h)
    (hp : 0 < p) (hq : 0 < q) (per : Axial b p q)
    (hk : 0 < k) (hP : 0 < P) (thin : ThinList ns)
    (ch : Chambers ns B P (fun x => h x - plane V k x))
    (bound : ∀ x, (h x - plane V k x).natAbs ≤ C) : Shape V k h := by
  let corr := fun x => h x - plane V k x
  let u := bias C corr
  have each (n : Site) (mem : n ∈ ns) : ∃ D r : Nat, 0 < r ∧ StripLaw u n B D r := by
    apply stripLaw_of_tails (thin n mem)
    intro X nx orth det
    exact env.tail hp hq per hk hP thin ch bound nx (thin n mem) orth det
  obtain ⟨T,r,hr,law⟩ := strip_sync each
  let D := T+B+1
  let M := P*r
  have hm := Nat.mul_pos hP hr
  refine ⟨ns ++ ns.map Point.perp,M,M,D,hk,hm,hm,?_⟩
  intro x y same
  have agree (n) (hn : n ∈ ns) := same.2.2 n (List.mem_append_left _ hn)
  by_cases narrow : ∃ n ∈ ns, (projection n x).natAbs ≤ B
  · obtain ⟨n,hn,small⟩ := narrow
    have eq := clip_small (agree n hn) (by unfold D; omega)
    have cmp := law n hn D (by unfold D; omega) M (Nat.dvd_mul_left r P) x y
      (Congruent.of_residues hm same.1 same.2.1) eq small
      (same.2.2 _ (List.mem_append_right _ (List.mem_map.mpr ⟨n,hn,rfl⟩)))
    exact (bias_same bound).mp cmp
  · have low := same.divide hm hm (Nat.dvd_mul_right P r) (Nat.dvd_mul_right P r)
    apply ch x y (Congruent.of_residues hP low.1 low.2.1)
    intro n hn
    exact clip_aligned (agree n hn) (by unfold D; omega) (by unfold D; omega)
      (Nat.le_of_not_gt (fun h => narrow ⟨n,hn,Nat.le_of_lt h⟩))

end Arena.Finite
