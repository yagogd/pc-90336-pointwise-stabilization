import Arena.AltTraceJoin
import Arena.PointGuard

/-! Coincidence on a cone pins down the whole affine function within
its slope. Every other slope that is dominated at infinity is strictly
smaller in the deep cone, by translating once in a separating direction. -/
namespace Arena.Alt.Trace
open Arena.Point Arena.Slope Arena.Pinned

variable {b : Field} {p q : Nat} {V : List Site} {H a : Signed} {e : Panel}
    {X Y X' Y' v : Site} {m : Int}

theorem deep_subset (det : determinant X' Y' ≠ 0)
    (sub : ∀ x, Cone X Y 0 x → Cone X' Y' 0 x) (R : Nat) :
    ∃ B, ∀ x, Cone X Y B x → Cone X' Y' R x := by
  obtain ⟨z,hz⟩ := depth_exists det R
  refine ⟨(projection X z).natAbs + (projection Y z).natAbs,?_⟩
  intro x hx
  have cmp (U : Site) : projection U (vec z x) = projection U x - projection U z :=
    dot_vec ..
  have h := sub (vec z x) (by unfold Cone at *; rw [cmp,cmp]; omega)
  unfold Cone at h ⊢
  rw [cmp,cmp] at h
  unfold Pinned.depth at hz
  omega

theorem interior_move (hp : 0 < p) (hq : 0 < q) (det : determinant X Y ≠ 0)
    (R : Nat) (x : Site) : ∃ j, Cone X Y R (moveBy p q j x) := by
  obtain ⟨j,hj⟩ := lattice_deep hp hq det
    ((R:Int) + (projection X x).natAbs + (projection Y x).natAbs)
  refine ⟨j,?_⟩
  unfold Pinned.depth at hj
  unfold Cone
  rw [move_shift,projection_shift,projection_shift]
  omega

theorem Joinable.equal (h : Joinable b p q V H e) (hp : 0 < p) (hq : 0 < q)
    (det : determinant X Y ≠ 0) (co : ∀ x, Cone X Y 0 x ↔ MaxAt V v (liftSlope p q x))
    (af : Affine p q v a) (fixed : Fixed H a m X Y) (eq : e.v = v) :
    ∀ x, e.f x + e.m = a x + m := by
  have sub (x : Site) (hx : Cone X Y 0 x) : Cone e.X e.Y 0 x :=
    (h.cone _).mpr (by rw [eq]; exact (co _).mp hx)
  obtain ⟨A,u⟩ := h.fix
  obtain ⟨B,hB⟩ := deep_subset h.det sub A
  obtain ⟨C,w⟩ := fixed
  intro x
  obtain ⟨j,inside⟩ := interior_move hp hq det (B+C) x
  have fe := u _ (hB _ (cone_nested _ _ B (B+C) (by omega) _ inside))
  have fa := w _ (cone_nested _ _ C (B+C) (by omega) _ inside)
  rw [h.aff,eq] at fe
  rw [af] at fa
  omega

theorem separating {w : Site} (ne : w ≠ v) : ∃ j, dot v j < dot w j := by
  let j := vec v w
  have nj : j ≠ O := by
    intro e
    have := plus_vec v w
    change shift v j = w at this
    rw [e,shift_O] at this
    exact ne this.symm
  have cmp : 0 < dot j (vec v w) := norm_pos nj
  rw [dot_vec,dot_symm j w,dot_symm j v] at cmp
  exact ⟨j,by omega⟩

theorem Joinable.strict (h : Joinable b p q V H e)
    (af : Affine p q v a) (fixed : Fixed H a m X Y) (ne : e.v ≠ v) :
    ∃ N, ∀ x, Cone X Y N x → e.f x + e.m + 1 ≤ a x + m := by
  obtain ⟨B,hB⟩ := h.low
  obtain ⟨R,hR⟩ := fixed
  obtain ⟨j,sep⟩ := separating ne
  let z := lattice p q j
  let T := R + radius X * B + 1 + (projection X z).natAbs + (projection Y z).natAbs
  refine ⟨T,?_⟩
  intro x hx
  have big : R ≤ projection Y (moveBy p q j x) ∧
      R + (radius X * B : Nat) + (1:Int) ≤ projection X (moveBy p q j x) := by
    change _ ≤ projection Y (shift x z) ∧ _ ≤ projection X (shift x z)
    rw [projection_shift,projection_shift]
    unfold Cone T at hx
    omega
  have far : B < radius (moveBy p q j x) := by
    apply Nat.lt_of_not_ge
    intro small
    have bd : (projection X (moveBy p q j x)).natAbs ≤ radius X * B := dot_bound X _ small
    omega
  have lo := hB _ far
  have ex := hR (moveBy p q j x) (by unfold Cone; omega)
  dsimp only at lo
  rw [h.aff] at lo
  rw [af] at ex
  omega

#print axioms Joinable.equal
#print axioms Joinable.strict
end Arena.Alt.Trace
