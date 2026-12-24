import Arena.AltSelection

/-! Profiles on the original rectangular lattice. The offsets are
normalised by the second profile at the origin. -/
namespace Arena.Alt.Face.Match
open Arena.Slope

variable {f : Face} {b : Field} {D W w : Nat} {c : f.Rates b D}
  {A : f.Columns b D W w} (M : Match c A)

def offset (i : Bool) (x : Site) := M.base (f.row i x) - M.base (f.row true O)
def level (i : Bool) (x : Site) := M.pos (f.row i x)
def centre (i : Bool) (x : Site) :=
  M.d*A.V i x (M.level i x) - M.a*M.level i x - M.offset i x
def vector := shift (times (M.d*f.m) f.indexZ) (times M.a f.indexY)
def profile (i : Bool) (x : Site) :=
  M.d*f.m*f.Z x + M.a*f.Y x + M.offset i x
def Q (x : Site) := f.m ≠ 0 ∨ M.offset true x < M.offset false x

theorem offset_move (i : Bool) (x t : Site) :
    M.offset i (moveBy f.p f.q t x) = M.offset i x := by rw [offset,offset,row_move]

theorem offset_pt (i : Bool) (x : Site) (z y : Int) :
    M.offset i (f.pt x z y) = M.offset i x := by rw [offset,offset,row_pt]

theorem periodic : Point.Periodic M.Q f.p f.q := by
  intro x t
  rw [Q,Q,offset_move,offset_move]

theorem affine (i : Bool) : Affine f.p f.q M.vector (M.profile i) := by
  intro x t
  have h := ((f.Z_affine.scale (M.d*f.m)).add (f.Y_affine.scale M.a)) x t
  unfold profile vector
  dsimp only at h
  rw [offset_move,h]
  omega

private theorem lin (x : Site) : dot M.vector x =
    M.d*f.m*dot f.indexZ x + M.a*dot f.indexY x := by
  simp only [vector,shift,times,dot]
  grind

theorem vector_t : dot M.vector f.t = M.d*f.m := by rw [lin,indexZ_t,indexY_t]; omega
theorem vector_s : dot M.vector f.s = M.a := by rw [lin,indexZ_s,indexY_s]; omega

theorem within (i : Bool) (x : Site) : (M.level i x).natAbs + w ≤ W := M.window _

theorem compare (i j : Bool) (x z : Site) (y : Int)
    (hy : (y - M.level i x).natAbs ≤ w) :
    M.d*A.V j z y - M.a*y - M.offset j z ≤ M.centre i x := by
  have h := M.cmp (f.row i x) (f.row j z) (y-M.level i x) hy
  rw [show M.pos (f.row i x) + (y-M.level i x) = y by unfold level; omega,
    Columns.values_row,Columns.values_row,Int.mul_sub,Int.mul_sub] at h
  unfold centre level offset
  unfold level at h
  omega

theorem compare_zero (i j : Bool) (x z : Site) :
    M.offset i x - M.offset j z ≤ M.d*(A.V i x (M.level i x)-A.V j z (M.level i x)) := by
  have h := M.compare i j x z (M.level i x) (by simp)
  unfold centre at h
  rw [Int.mul_sub]
  omega

theorem offset_close (i : Bool) (x z : Site) :
    M.offset i x - M.offset i z ≤ M.d*(2*↑(f.spread D)) := by
  have h := A.V_close i x z (M.level i x)
  exact Int.le_trans (M.compare_zero i i x z)
    (Int.mul_le_mul_of_nonneg_left (by omega) (Int.le_of_lt M.den))

theorem offset_gap (x : Site) :
    M.d*(A.U x (M.level true x)-A.V true x (M.level true x)) ≤
      M.offset false x - M.offset true x := by
  have h := M.compare_zero true false x x
  rw [Columns.V_main,Int.mul_sub] at h
  rw [Int.mul_sub]
  omega

theorem ordered (x : Site) : M.offset true x ≤ M.offset false x := by
  have h := (A.V_all true x (M.level true x)).2
  have := Int.mul_nonneg (Int.le_of_lt M.den)
    (show 0 ≤ A.U x (M.level true x)-A.V true x (M.level true x) by omega)
  have := M.offset_gap x
  omega

theorem profile_le (x : Site) : M.profile true x ≤ M.profile false x := by
  unfold profile
  have := M.ordered x
  omega

theorem noQ {x : Site} (hx : ¬ M.Q x) :
    f.m = 0 ∧ M.offset true x = M.offset false x := by
  unfold Q at hx
  have := M.ordered x
  omega

theorem marked {x : Site} (hx : ¬ M.Q x) (z : Site) :
    A.V true z (M.level true z) = A.lower z (M.level true z) := by
  obtain ⟨hm,eq⟩ := M.noQ hx
  have h1 := M.offset_close false z x
  have h2 := M.offset_close true x z
  have h3 := M.offset_gap z
  have e : M.d*(f.clipSize D:Int) = 2*(M.d*(2*↑(f.spread D))) + M.d := by
    rw [show (f.clipSize D:Int) = 4*↑(f.spread D)+1 by unfold clipSize; omega]
    grind
  have strong : A.U z (M.level true z) - ↑(f.clipSize D) < A.V true z (M.level true z) := by
    apply Classical.byContradiction
    intro hg
    have := Int.mul_le_mul_of_nonneg_left
      (show (f.clipSize D:Int) ≤ A.U z (M.level true z) - A.V true z (M.level true z)
        by omega) (Int.le_of_lt M.den)
    have := M.den
    omega
  rw [Columns.V_shadow A hm] at strong ⊢
  omega

theorem interval {x : Site} (hx : ¬ M.Q x) :
    M.d*c.left ≤ c.den*M.a ∧ c.den*M.a ≤ M.d*c.right :=
  M.rate x (M.noQ hx).1 (M.marked hx x)

end Arena.Alt.Face.Match
