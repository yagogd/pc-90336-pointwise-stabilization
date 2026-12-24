import Arena.AltAtlasOutside
import Arena.AltAtlas

/-! A chamber cut out by strict integral inequalities lies between
two of their boundary lines, after also fixing an ordinary quadrant. -/
namespace Arena.Alt
open Arena.Point

variable {X Y n x y z : Site} {B : Nat} {ns : List Site} {P : Site → Prop}

theorem coord_split (X Y n z : Site) :
    determinant X Y * projection n z =
      determinant n Y * projection X z + determinant X n * projection Y z := by
  simp only [determinant,projection]
  grind

private theorem left_pos {a d t r s l : Int} (ht : 0 < t) (hl : 0 < l)
    (hr : 0 < r) (hs : 0 < s) (eq : t*l = a*r + d*s) (neg : a < 0) : 0 < d := by
  have pos := Int.mul_pos ht hl
  have left := Int.mul_neg_of_neg_of_pos neg hr
  apply Int.lt_of_not_ge
  intro low
  have := Int.mul_nonpos_of_nonpos_of_nonneg low (Int.le_of_lt hs)
  omega

private theorem clip_wedge (det : 0 < determinant X Y)
    (px : 0 < projection X x) (py : 0 < projection Y x) (pn : 0 < projection n x)
    (hx : P X) (hy : P Y) (hn : P n) :
    ∃ U V, P U ∧ P V ∧ 0 < determinant U V ∧
      ∀ z, 0 ≤ projection U z → 0 ≤ projection V z →
        0 ≤ projection X z ∧ 0 ≤ projection Y z ∧ 0 ≤ projection n z := by
  have eq := coord_split X Y n x
  by_cases a : determinant n Y < 0
  · have d := left_pos det pn px py eq a
    refine ⟨X,n,hx,hn,d,?_⟩
    intro z zx zn
    refine ⟨zx,?_,zn⟩
    have := coord_split X Y n z
    have := Int.mul_nonneg (Int.le_of_lt det) zn
    have := Int.mul_nonpos_of_nonpos_of_nonneg (Int.le_of_lt a) zx
    apply Int.le_of_mul_le_mul_left _ d
    rw [Int.mul_zero]
    omega
  by_cases d : determinant X n < 0
  · rw [Int.add_comm] at eq
    have c := left_pos det pn py px eq d
    refine ⟨n,Y,hn,hy,c,?_⟩
    intro z zn zy
    refine ⟨?_,zy,zn⟩
    have := coord_split X Y n z
    have := Int.mul_nonneg (Int.le_of_lt det) zn
    have := Int.mul_nonpos_of_nonpos_of_nonneg (Int.le_of_lt d) zy
    apply Int.le_of_mul_le_mul_left _ c
    rw [Int.mul_zero]
    omega
  refine ⟨X,Y,hx,hy,det,?_⟩
  intro z zx zy
  refine ⟨zx,zy,?_⟩
  apply Int.le_of_mul_le_mul_left _ det
  rw [Int.mul_zero,coord_split]
  exact Int.add_nonneg (Int.mul_nonneg (by omega) zx) (Int.mul_nonneg (by omega) zy)

theorem wedge_basis (pos : ∀ n, P n → 0 < projection n x)
    (det : 0 < determinant X Y) (hx : P X) (hy : P Y) (ok : ∀ n ∈ ns, P n) :
    ∃ U V, P U ∧ P V ∧ 0 < determinant U V ∧
      ∀ z, 0 ≤ projection U z → 0 ≤ projection V z → ∀ n ∈ ns, 0 ≤ projection n z := by
  induction ns with
  | nil => exact ⟨_,_,hx,hy,det,by simp⟩
  | cons n ns ih =>
    obtain ⟨L,R,l,r,lr,cone⟩ := ih (fun m h => ok m (List.mem_cons_of_mem _ h))
    have hn := ok n (by simp)
    obtain ⟨U,V,a,d,uv,cut⟩ := clip_wedge lr (pos _ l) (pos _ r) (pos _ hn) l r hn
    refine ⟨_,_,a,d,uv,?_⟩
    intro z ha hd m hm
    obtain ⟨zl,zr,zn⟩ := cut z ha hd
    rcases List.mem_cons.mp hm with rfl|e
    · exact zn
    · exact cone z zl zr m e

def Aligned (B : Nat) (n x y : Site) : Prop :=
  (B ≤ projection n x ∧ B ≤ projection n y) ∨
    (projection n x ≤ -(B:Int) ∧ projection n y ≤ -(B:Int))

def Sectors (ns : List Site) (B : Nat) (u : Field) : Prop :=
  ∀ x y, (∀ n ∈ ns, Aligned B n x y) → u x = u y

def AxesIn (ns : List Site) : Prop := (1,0) ∈ ns ∧ (0,1) ∈ ns

def ThinList (ns : List Site) : Prop := ∀ n ∈ ns, n ≠ O

def Inside (B H : Nat) (x y n : Site) : Prop :=
  radius n ≤ H ∧ B ≤ projection n x ∧ B ≤ projection n y

theorem Aligned.side (h : Aligned B n x y) (le : radius n ≤ H) :
    Inside B H x y n ∨ Inside B H x y (neg n) := by
  rcases h with a|a
  · exact .inl ⟨le,a⟩
  · right
    simp only [Inside,negative_radius,projection_neg]
    omega

theorem start_axes (axes : AxesIn ns) (agree : ∀ n ∈ ns, Aligned B n x y) :
    ∃ X Y, Inside B (atlasSize ns) x y X ∧ Inside B (atlasSize ns) x y Y ∧
      0 < determinant X Y := by
  rcases (agree _ axes.1).side (atlasSize_le axes.1) with a|a <;>
    rcases (agree _ axes.2).side (atlasSize_le axes.2) with d|d
  · exact ⟨_,_,a,d,by decide⟩
  · exact ⟨_,_,d,a,by decide⟩
  · exact ⟨_,_,d,a,by decide⟩
  · exact ⟨_,_,a,d,by decide⟩

end Arena.Alt
