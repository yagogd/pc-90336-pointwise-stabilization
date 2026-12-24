import Arena.AltTraceRigid

/-! Primitive-period criterion for a locally maximal capped trace. -/
namespace Arena.Alt.Trace
open Arena.Point Arena.Slope

variable {b : Field} {u c : Signed} {X Y : Site} {B k : Nat}

theorem primitive (per : Period b X) (cap : Cyl X c) (hu : Rigid b c u)
    (pk : 0 < k) (repeat' : Cyl (times k X) u)
    (orth : projection Y X = 0) (det : determinant Y X ≠ 0)
    (tails : ∀ x, B < (projection Y x).natAbs → u (shift x X) = u x) : Cyl X u := by
  intro z
  apply Classical.byContradiction
  intro neq
  have nx : X ≠ O := by intro h; apply det; simp [h,determinant,O]
  let v (x : Site) := u (shift x X)
  have hv : Rigid b c v := hu.translated per cap
  have rv : Cyl (times k X) v := by
    intro x; unfold v
    rw [shift_assoc,shift_comm (times k X),← shift_assoc,repeat']
  let D (x : Site) := v x ≠ u x
  have bd (x : Site) (h : D x) : (projection Y x).natAbs ≤ B :=
    Nat.le_of_not_gt (fun e => h (tails x e))
  obtain ⟨w,hw,peak⟩ := intMax D (projection Y) z neq B (by
    intro x hx; have := bd x hx; omega)
  let P (x : Site) := u x < v x
  let Q (x : Site) := v x < u x
  have dp (x : Site) (hx : P x) : D x := (Int.ne_of_lt hx).symm
  have dq (x : Site) (hx : Q x) : D x := Int.ne_of_lt hx
  obtain ⟨x,xe,xp⟩ := less_on_row (x:=w) pk repeat' orth hw
  obtain ⟨y,ye,yq⟩ := less_on_row (x:=w) (u:=fun y => -u y) pk
    (fun y => congrArg Neg.neg (repeat' y)) orth (by
      change u (shift w X) ≠ u w at hw; omega)
  change P x at xp
  have qy : Q y := by unfold Q v; omega
  have ip : Invariant P (times k X) := by
    intro t; unfold P; rw [repeat',rv]
  have iq : Invariant Q (times k X) := by
    intro t; unfold Q; rw [repeat',rv]
  obtain ⟨d,a⟩ := escaping_run ip pk nx orth det (B:=B) (fun t h => bd _ (dp t h))
    (hu.escapes hv.good hv.below xp)
  obtain ⟨e,b⟩ := escaping_run iq pk nx orth det (B:=B) (fun t h => bd _ (dq t h))
    (hv.escapes hu.good hu.below qy)
  obtain ⟨t,hp,hq⟩ := top_cross a b det xe ye (fun t h => peak _ (dp t h))
    (fun t h => peak _ (dq t h))
  exact Int.lt_irrefl _ (Int.lt_trans hp hq)

#print axioms primitive

end Arena.Alt.Trace
