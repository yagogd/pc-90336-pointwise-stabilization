import Arena.AltTraceCross
import Arena.TiltTrace

/-! Local maximality under a ceiling is preserved by shifts along the
cylinder. It rules out finite sign components. -/
namespace Arena.Alt.Trace
open Arena.Point Arena.Slope

variable {b : Field} {u v c : Signed} {x y X Y : Site} {B k : Nat}

structure Rigid (b : Field) (c u : Signed) : Prop where
  good : Good b u
  below : ∀ x, u x ≤ c x
  fixed : ∀ v, Good b v → (∀ x, v x ≤ c x) →
    (∃ n : Nat, ∀ x, n < radius x → v x = u x) → ∀ x, v x ≤ u x

theorem Rigid.escapes (hu : Rigid b c u) (hv : Good b v) (cv : ∀ x, v x ≤ c x)
    (lt : u x < v x) : Escapes (fun y => u y < v y) x := by
  classical
  intro n
  apply Classical.byContradiction
  intro small
  let P (y : Site) := Reach (fun z => u z < v z) x y
  let w (y : Site) := if P y then max (u y) (v y) else u y
  have hw : Good b w := hu.good.splice (U:=P) hv (by
    intro i j hi e hj
    exact Int.le_of_not_gt (fun h => hj (.step hi e h)))
  have out (i : Site) (h : n < radius i) : ¬ P i := fun hi => small ⟨i,hi,h⟩
  have e := hu.fixed w hw
    (by intro i; have := cv i; have := hu.below i; unfold w; split <;> omega)
    ⟨n,by intro i h; simp only [w,out i h,↓reduceIte]⟩ x
  have px : P x := .base lt
  simp only [w,px,↓reduceIte] at e
  omega

theorem undo (x t : Site) : shift (shift x (neg t)) t = x := by
  apply Prod.ext <;> simp only [shift,neg] <;> omega

theorem redo (x t : Site) : shift (shift x t) (neg t) = x := by
  apply Prod.ext <;> simp only [shift,neg] <;> omega

theorem Rigid.translated (hu : Rigid b c u) (per : Period b X) (cap : Cyl X c) :
    Rigid b c (fun x => u (shift x X)) := by
  refine ⟨hu.good.move per,fun x => by rw [← cap x]; exact hu.below _,?_⟩
  rintro v hv cv ⟨n,h⟩ x
  have a : ∀ y, v (shift y (neg X)) ≤ c y := by
    intro y
    have := cv (shift y (neg X))
    rw [show c (shift y (neg X)) = c y from cap.neg y] at this
    exact this
  have out (y : Site) (hy : n + radius X < radius y) : v (shift y (neg X)) = u y := by
    have e := radius_add (shift y (neg X)) X
    rw [undo] at e
    rw [h _ (by omega),undo]
  have z := hu.fixed _ (hv.move per.minus) a ⟨_,out⟩ (shift x X)
  change v (shift (shift x X) (neg X)) ≤ _ at z
  rwa [redo] at z

theorem less_on_row (pk : 0 < k) (per : Cyl (times k X) u)
    (orth : projection Y X = 0) (diff : u (shift x X) ≠ u x) :
    ∃ z, projection Y z = projection Y x ∧ u z < u (shift z X) := by
  apply Classical.byContradiction
  intro h
  have mono (z : Site) (row : projection Y z = projection Y x) : u (shift z X) ≤ u z :=
    Int.le_of_not_gt (fun e => h ⟨z,row,e⟩)
  have it (n : Nat) : u (shift (shift x X) (times n X)) ≤ u (shift x X) := by
    induction n with
    | zero => simp [shift_O]
    | succ n ih =>
      rw [Int.natCast_succ,times_add,times_one,← shift_assoc]
      exact Int.le_trans (mono _ (by
        rw [projection_shift,projection_shift,show projection Y (times n X) = _ from projection_sc Y n X,orth,Int.mul_zero]; omega)) ih
  have ee : shift X (times (k-1 : Nat) X) = times k X := by
    rw [show (k:Int) = (((k-1 : Nat):Int) + 1) by omega,times_add,times_one,shift_comm]
  have a := it (k-1)
  rw [shift_assoc,ee,per] at a
  exact diff (Int.le_antisymm (mono _ rfl) a)

end Arena.Alt.Trace
