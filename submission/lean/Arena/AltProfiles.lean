import Arena.AltColumns

/-! Two families of profiles are used simultaneously. The second family
is clipped from below. If a rounded height of that family agrees with a
height of the first family, no selected second-family maximum is clipped. -/
namespace Arena.Alt.Face
open Arena.Slope

variable (f : Face)

abbrev Row := Bool × Cell f.p f.q
def row (a : Bool) (x : Site) : f.Row := (a,Alt.cell f.hp f.hq x)
def rows : List f.Row :=
  [false,true].flatMap fun a => (residuesBox f.p f.q).attach.map (fun x => (a,x))

theorem rows_mem (i : f.Row) : i ∈ f.rows := by
  rcases i with ⟨a,x⟩
  apply List.mem_flatMap.mpr
  refine ⟨a,by cases a <;> simp,List.mem_map.mpr ⟨x,?_,rfl⟩⟩
  simp

theorem row_move (a : Bool) (x i : Site) :
    f.row a (moveBy f.p f.q i x) = f.row a x := by rw [row,row,cell_move]

theorem row_pt (a : Bool) (x : Site) (z y : Int) :
    f.row a (f.pt x z y) = f.row a x := by
  unfold row
  apply Prod.ext
  · rfl
  exact Subtype.ext (f.rep_pt x z y)

def clipSize (D : Nat) := 4 * f.spread D + 1
def heightBound (D : Nat) := f.spread D + f.clipSize D + 1

namespace Columns
variable {f} {b : Field} {D W w : Nat} (A : f.Columns b D W w)

theorem U_read (x : Site) (hx : 0 ≤ f.Z x) :
    A.h x - f.m * f.Z x ≤ A.U x (f.Y x) := by
  have := A.dom x _ (f.Y x) hx
  rwa [point_decomp] at this

theorem U_rep (x : Site) (y : Int) : A.U (repOf f.p f.q x) y = A.U x y := by
  have e (z : Int) : f.pt (repOf f.p f.q x) z y = f.pt x z y := by rw [pt,rep_id]; rfl
  apply Int.le_antisymm
  · obtain ⟨z,hz,eq⟩ := A.attain (repOf f.p f.q x) y
    rw [e] at eq
    rw [← eq]
    exact A.dom _ _ _ hz
  · obtain ⟨z,hz,eq⟩ := A.attain x y
    rw [← eq,← e]
    exact A.dom _ _ _ hz

theorem U_close (x : Site) (y : Int) :
    A.U x y ≤ A.U O y + ↑(f.spread D) ∧ A.U O y ≤ A.U x y + ↑(f.spread D) := by
  obtain ⟨z,hz,eq⟩ := A.attain x y
  obtain ⟨s,hs,eq'⟩ := A.attain O y
  have := A.dom O z y hz
  have := A.dom x s y hs
  have := (f.pt_close A.slope x z y).1
  have := (f.pt_close A.slope x s y).2
  omega

def lower (x : Site) (y : Int) := A.G (f.pt x 0 y)

theorem lower_close (x : Site) (y : Int) :
    A.lower x y ≤ A.lower O y + ↑(f.spread D) ∧
    A.lower O y ≤ A.lower x y + ↑(f.spread D) :=
  f.pt_close (A.trace.slope A.slope) x 0 y

theorem lower_le (hm : f.m = 0) (x : Site) (y : Int) :
    A.lower x y ≤ A.U x y := by
  obtain ⟨k,_,eq⟩ := A.trace.hit (f.pt x 0 y) 0
  have e := f.point_slide x 0 y k
  rw [Int.zero_add] at e
  have := A.dom x k y (by omega)
  rw [e,eq,hm,Int.zero_mul,Int.sub_zero] at this
  exact this

def V (a : Bool) (x : Site) (y : Int) :=
  if a = true ∧ f.m = 0 then max (A.lower x y) (A.U x y - ↑(f.clipSize D)) else A.U x y

theorem V_main (x : Site) (y : Int) : A.V false x y = A.U x y := by simp [V]

theorem V_shadow (hm : f.m = 0) (x : Site) (y : Int) :
    A.V true x y = max (A.lower x y) (A.U x y - ↑(f.clipSize D)) := by simp [V,hm]

theorem lower_shadow (hm : f.m = 0) (x : Site) (y : Int) :
    A.lower x y ≤ A.V true x y := by rw [V_shadow _ hm]; omega

theorem V_all (a : Bool) (x : Site) (y : Int) :
    A.U x y - ↑(f.clipSize D) ≤ A.V a x y ∧ A.V a x y ≤ A.U x y := by
  unfold V
  split
  next h => have := A.lower_le h.2 x y; omega
  next => omega

theorem V_close (a : Bool) (x z : Site) (y : Int) :
    A.V a x y ≤ A.V a z y + 2 * ↑(f.spread D) := by
  have := A.U_close x y
  have := A.U_close z y
  have := A.lower_close x y
  have := A.lower_close z y
  unfold V
  split <;> omega

def values (i : f.Row) (y : Int) := A.V i.1 i.2.val y

theorem values_row (a : Bool) (x : Site) (y : Int) :
    A.values (f.row a x) y = A.V a x y := by
  change A.V a (repOf f.p f.q x) y = A.V a x y
  have e : A.lower (repOf f.p f.q x) y = A.lower x y := by
    simp only [lower,pt,rep_id]
  rw [V,V,e,U_rep]

theorem values_bound (i : f.Row) (y : Int) :
    -(f.heightBound D : Int) ≤ A.values i y - A.U O y ∧
    A.values i y - A.U O y ≤ (f.heightBound D : Int) - 1 := by
  have := A.V_all i.1 i.2.val y
  have := A.U_close i.2.val y
  unfold values heightBound
  omega

def residual (N c o : Int) (i : f.Row) (y : Int) :=
  N * (A.values i (o+y) - A.U O o) - c*y

theorem residual_bounds {H κ : Nat} {N c o : Int}
    (hs : f.Support (A.U O) H 1 κ N c o) :
    (∀ i ∈ f.rows, -((f.heightBound D:Int)*N) ≤ A.residual N c o i 0) ∧
    (∀ i ∈ f.rows, ∀ y : Int, y.natAbs ≤ H →
      A.residual N c o i y ≤ (f.heightBound D:Int)*N) := by
  have hN := Int.le_of_lt hs.1
  constructor
  · intro i _
    have := Int.mul_le_mul_of_nonneg_left (A.values_bound i o).1 hN
    rw [Int.mul_neg,Int.mul_comm N (f.heightBound D:Int)] at this
    simpa [residual] using this
  intro i _ y hy
  have h := hs.2.2.2 y hy
  simp only [Int.natCast_one,Int.one_mul] at h
  have hb := Int.mul_le_mul_of_nonneg_left (A.values_bound i (o+y)).2 hN
  rw [Int.mul_sub,Int.mul_sub,Int.mul_one,Int.mul_comm N (f.heightBound D:Int)] at hb
  rw [Int.mul_sub] at h
  rw [residual,Int.mul_sub]
  omega

end Columns
end Arena.Alt.Face
