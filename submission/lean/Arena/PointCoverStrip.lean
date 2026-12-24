import Arena.PointPump

/-!
Verification of extinction on a strip. Clamping the exterior to four
makes every exterior site available from the first round, even when
the unmodified background has negative signed heights.
-/
namespace Arena.Point

open Arena.Slope

def clamped (c : Signed) (Y : Site) (N : Nat) : Signed :=
  fun x => if (projection Y x).natAbs ≤ N then c x else 4

structure Sweeps (c : Signed) (A : Site → Prop) (X Y : Site) (N R : Nat)
    (v : Site) (P : List Site) : Prop where
  pump : Pump (clamped c Y N) A X R v P
  fixY : projection Y v = 0
  cover : ∀ x, (projection Y x).natAbs ≤ N → R ≤ projection X x →
    projection X x ≤ R + projection X v → x ∈ P

structure CoverStrip (c : Signed) (A : Site → Prop) (X Y : Site) (N R : Nat)
    (v w : Site) (P Q : List Site) : Prop where
  det : determinant X Y ≠ 0
  right : Sweeps c A X Y N R v P
  left : Sweeps c A (neg X) Y N R w Q
  middle : ∀ x, (projection Y x).natAbs ≤ N → (projection X x).natAbs ≤ R →
    Fire (clamped c Y N) A x

variable {b : Field} {c : Signed} {A T : Site → Prop} {x y z v w X Y : Site}
variable {p q N R : Nat} {P Q : List Site}

theorem clamped_inside (h : SQuota (clamped c Y N) T x) : (projection Y x).natAbs ≤ N := by
  by_cases e : (projection Y x).natAbs ≤ N
  · exact e
  · simp only [SQuota,clamped,ite_eq_right e] at h
    omega

theorem Sweeps.high (h : Sweeps c A X Y N R v P)
    (inside : (projection Y x).natAbs ≤ N) (high : R ≤ projection X x) :
    Fire (clamped c Y N) A x := by
  let k := ((projection X x - R) / projection X v).toNat
  have pos := h.pump.rise
  have eq : (k : Int) = (projection X x - R) / projection X v :=
    Int.toNat_of_nonneg (Int.ediv_nonneg (by omega) (by omega))
  let a := vec (times k v) x
  have ya : projection Y a = projection Y x := by
    rw [show a = _ from rfl,projection_vec,projection_times,h.fixY,Int.mul_zero,Int.sub_zero]
  have xa : projection X a = (R : Int) + (projection X x - R) % projection X v := by
    rw [show a = _ from rfl,projection_vec,projection_times,eq,Int.mul_comm]
    have := Int.emod_add_mul_ediv (projection X x - R) (projection X v)
    omega
  have lo := Int.emod_nonneg (projection X x - R) (Int.ne_of_gt pos)
  have hi := Int.emod_lt_of_pos (projection X x - R) pos
  have mem := h.cover a (ya ▸ inside) (by omega) (by omega)
  have f := h.pump.advance k a mem
  rw [shift_comm,show a = _ from rfl,plus_vec] at f
  exact f

theorem CoverStrip.all (h : CoverStrip c A X Y N R v w P Q) (x : Site) :
    Fire (clamped c Y N) A x := by
  by_cases inside : (projection Y x).natAbs ≤ N
  · by_cases hi : R ≤ projection X x
    · exact h.right.high inside hi
    by_cases lo : R ≤ projection (neg X) x
    · exact h.left.high inside lo
    rw [projection_neg] at lo
    exact h.middle x inside (by omega)
  · intro T _ quota tx
    exact inside (clamped_inside (quota x tx trivial))

theorem CoverStrip.empty (h : CoverStrip c A X Y N R v w P Q)
    (avoid : ∀ x, T x → ¬ A x) (quota : ∀ x, T x → SQuota c T x)
    (inBand : ∀ x, T x → (projection Y x).natAbs ≤ N) : ∀ x, ¬ T x := by
  intro x
  apply h.all x T avoid
  intro z hz _
  simpa only [SQuota,clamped,ite_eq_left (inBand _ hz)] using quota z hz

end Arena.Point
