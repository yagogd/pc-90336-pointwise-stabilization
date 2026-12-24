import Arena.PointConeNarrow

/-!
One transverse path inside a cone suffices to repeat activation.
The first crossing prevents escape through the left cut. For a tangent
polar vector the other cut is avoided by a width bound alone.
-/
namespace Arena.Point

open Arena.Slope

variable {b : Field} {c : Signed} {A B T : Site → Prop} {x y z v u X Y W : Site}
    {r M L R : Int} {K J : Nat}

theorem tube_bottom (det : determinant W X ≠ 0) (path : Reach B x y)
    (low : ∀ a, B a → r < projection X a)
    (top : ∀ a, B a → projection X a < projection X v)
    (left : projection W x + J < projection W v) (right : projection W v + J ≤ projection W y)
    (w : Reach (fun a => ¬ Grow c B (tube W (projection W v) J) a ∧
      tube W (projection W v) J a) v z) : r < projection X z := by
  apply Int.lt_of_not_ge
  intro small
  obtain ⟨a,ba,ta⟩ := Planar.barrier det path w.symm
    (fun _ ha => .inr (Int.lt_of_le_of_lt small (low _ ha))) (.inr top)
    (fun _ ha => by have := ha.2; unfold tube at this; omega)
    (.inr (fun _ ha => by have := ha.2; unfold tube at this; omega))
  exact ta.1 (.seed ba)

theorem cone_bridge (pos : 0 < projection X u) (ny : 0 ≤ projection Y u)
    (match' : ∀ z, r < projection X z → r < projection Y z → c z = b z)
    (path : Reach B x y)
    (range : ∀ z, B z → r < projection X z ∧ r < projection Y z ∧
      projection X z < projection X v ∧ (0 < projection Y u → projection Y z < projection Y v))
    (test : Alt.Escape b K (neg X) (perp u) v)
    (left : projection (perp u) x + (K + radius (perp u) : Nat) < projection (perp u) v)
    (right : projection (perp u) v + (K + radius (perp u) : Nat) ≤ projection (perp u) y)
    (gap : projection (perp u) v + (K + radius (perp u) : Nat) ≤ projection (perp u) x + J)
    (high : r + ((determinant X Y).natAbs * J : Nat) < projection Y x) :
    Grow c B (tube (perp u) (projection (perp u) v) (K+radius (perp u))) v := by
  let W := perp u
  let U := tube W (projection W v) (K+radius W)
  let T (a : Site) := ¬ Grow c B U a ∧ U a
  let C := Reach T v
  apply Classical.byContradiction
  intro no
  have root : C v := .base ⟨no,by simp [U,tube]⟩
  have first (z : Site) (hz : C z) : r < projection X z :=
    tube_bottom (by rw [perp_det]; omega) path (fun _ h => (range _ h).1)
      (fun _ h => (range _ h).2.2.1) left right hz
  have second (z : Site) (hz : C z) : r < projection Y z := by
    by_cases up : 0 < projection Y u
    · exact tube_bottom (by rw [perp_det]; omega) path (fun _ h => (range _ h).2.1)
        (fun _ h => (range _ h).2.2.2 up) left right hz
    · have eq : projection Y u = 0 := by omega
      have side : (projection (perp u) x - projection (perp u) z).natAbs ≤ J := by
        have := hz.finish.2
        unfold U tube W at this
        omega
      have := cone_loss (Y:=Y) (L:=0) pos side (by rw [eq,Int.zero_mul]; omega)
      omega
  have quota (z : Site) (hz : C z) (room : Alt.HalfStrip K (neg X) W v z) :
      Quota b C z := by
    have q := (Grow.out hz.finish.1 hz.finish.2).mono (Q:=C) (fun a e ha => by
      apply hz.step e
      refine ⟨ha,?_⟩
      unfold U tube
      have := projection_step W e
      have := projection_step W e.symm
      have := room.2
      omega)
    rw [SQuota,match' z (first z hz) (second z hz)] at q
    unfold Quota
    omega
  obtain ⟨a,ha,_,far⟩ := test C root quota (projection X v - r + 1)
  have := first a ha
  rw [projection_neg,projection_neg] at far
  omega

theorem forward_both {p q : Nat} (hp : 0 < p) (hq : 0 < q)
    (pos : 0 < projection X u) (per : Periodic A p q) (base : A x) (L : Int) :
    ∃ z, A z ∧ projection (perp u) z = projection (perp u) x ∧
    L < projection X z ∧ (0 < projection Y u → L < projection Y z) := by
  let k := (L - projection X x).natAbs + (L - projection Y x).natAbs + 1
  let m := (k : Int) * ((p:Int)*q)
  have period : 0 < (p:Int)*q := Int.mul_pos (by omega) (by omega)
  have large : (k : Int) ≤ m := by
    have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ (p:Int)*q by omega)
      (show 0 ≤ (k:Int) by omega)
    simpa only [Int.mul_one,m]
  have rise (n : Site) (hn : 0 < projection n u) :
      (k:Int) ≤ m * projection n u := by
    have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ projection n u by omega)
      (show 0 ≤ m by omega)
    rw [Int.mul_one] at this
    omega
  refine ⟨_,move_sc per base u k,?_,?_,?_⟩
  · rw [projection_shift,projection_sc,projection_perp,Int.mul_zero,Int.add_zero]
  · rw [projection_shift,projection_sc]
    have := rise X pos
    unfold m k at this
    unfold k
    omega
  · intro up
    rw [projection_shift,projection_sc]
    have := rise Y up
    unfold m k at this
    unfold k
    omega

end Arena.Point
