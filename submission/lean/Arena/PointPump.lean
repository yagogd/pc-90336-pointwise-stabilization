import Arena.PointGrow
import Arena.PointSink

/-!
Repeatable finite seeds. The displacement need only be monotone for
the signed table on the updating half-plane. Nothing is required of
the original seeds under that translation.
-/
namespace Arena.Point

open Arena.Slope

def Fire (c : Signed) (A : Site → Prop) := Grow c A (fun _ => True)

structure Pump (c : Signed) (A : Site → Prop) (Y : Site) (r : Int)
    (v : Site) (P : List Site) : Prop where
  rise : 0 < projection Y v
  period : ∀ x, r ≤ projection Y x → c x ≤ c (shift x v)
  start : ∀ x ∈ P, Fire c A x
  step : ∀ x ∈ P, Grow c (fun y => y ∈ P) (fun y => r ≤ projection Y y) (shift x v)
  nonempty : ∃ x, x ∈ P

def Shoots (c : Signed) (A : Site → Prop) (Y : Site) : Prop :=
  ∃ r v P, Pump c A Y r v P

variable {b : Field} {c : Signed} {A U : Site → Prop} {x y z i u v X Y : Site}
variable {p q : Nat} {r : Int} {P : List Site}

theorem projection_times (n : Site) (k : Int) (u : Site) :
    projection n (times k u) = k * projection n u := dot_times ..

theorem projection_vec (n x y : Site) : projection n (vec x y) = projection n y - projection n x :=
  dot_vec ..

theorem period_iterate (period : ∀ x, r ≤ projection Y x → c x ≤ c (shift x v))
    (rise : 0 < projection Y v) (k : Nat) (x : Site) (high : r ≤ projection Y x) :
    c x ≤ c (shift x (times k v)) := by
  induction k with
  | zero => simp [shift_O]
  | succ k ih =>
    rw [Int.natCast_succ,times_add,times_one,← shift_assoc]
    refine Int.le_trans ih (period _ ?_)
    rw [projection_shift,projection_times]
    have := Int.mul_nonneg (Int.natCast_nonneg k) (Int.le_of_lt rise)
    omega

theorem Pump.advance (h : Pump c A Y r v P) (k : Nat) :
    ∀ x ∈ P, Fire c A (shift x (times k v)) := by
  induction k with
  | zero =>
    intro x hx
    simpa [shift_O] using h.start x hx
  | succ k ih =>
    intro x hx
    rw [Int.natCast_succ,Int.add_comm,times_add,times_one,← shift_assoc]
    exact (h.step x hx).move _ ih (fun z hz => ⟨trivial,period_iterate h.period h.rise k z hz⟩)

theorem Shoots.high (h : Shoots c A Y) (M : Int) :
    ∃ z, Fire c A z ∧ M < projection Y z := by
  obtain ⟨r,v,P,g⟩ := h
  obtain ⟨x,hx⟩ := g.nonempty
  let k := (M - projection Y x).natAbs + 1
  refine ⟨_,g.advance k x hx,?_⟩
  rw [projection_shift,projection_times]
  have h := Int.mul_le_mul_of_nonneg_left (show 1 ≤ projection Y v from g.rise)
    (Int.natCast_nonneg k)
  rw [Int.mul_one] at h
  dsimp only [k] at *
  omega

theorem Shoots.escape (h : Shoots c A Y) (M : Int) (base : ∀ z, A z → projection Y z ≤ M)
    (stable : ∀ z, M < projection Y z → c z ≤ 3) (T : Site → Prop)
    (avoid : ∀ z, T z → ¬ A z) (quota : ∀ z, T z → SQuota c T z) :
    SideExit T Y M := by
  intro L
  obtain ⟨z,gz,fz⟩ := h.high L
  obtain ⟨x,small,path⟩ := Grow.reaches gz (fun y => projection Y y ≤ M) base
    (fun z _ high => stable _ (by omega))
  exact ⟨x,z,path.mono (fun _ k => k T avoid (fun w e _ => quota w e)),small,fz⟩

end Arena.Point
