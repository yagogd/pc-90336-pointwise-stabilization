import Arena.Core
namespace Arena

/-- Two arbitrary positive periods (minus one), and columns of heights.
The total decoding uses zero padding, ignores extras and reduces heights
modulo four. Every usual rectangular stable table is decoded unchanged. -/
abbrev Input := Nat × Nat × List (List Nat)
def width (a : Input) : Nat := a.1 + 1
def height (a : Input) : Nat := a.2.1 + 1
def residue (x : Int) (p : Nat) : Nat := (x % (p:Int)).toNat
def background (a : Input) : Field := fun x =>
  ((a.2.2.getD (residue x.1 (width a)) []).getD (residue x.2 (height a)) 0) % 4

def Axial (b : Field) (p q : Nat) : Prop :=
  ∀ (x : Site) (i j : Int), b (x.1 + i * (p:Int), x.2 + j * (q:Int)) = b x
def RankTwo (b : Field) : Prop := ∃ a c : Site,
  a.1 * c.2 - a.2 * c.1 ≠ 0 ∧
  ∀ (x : Site) (i j : Int),
    b (x.1 + i * a.1 + j * c.1, x.2 + i * a.2 + j * c.2) = b x

theorem background_stable (a : Input) : Stable (background a) := by
  intro x
  unfold background
  omega

theorem background_axial (a : Input) : Axial (background a) (width a) (height a) := by
  intro x i j
  simp only [background, residue, Int.add_mul_emod_self_right]

theorem axial_rank {b : Field} {p q : Nat} (hp : 0 < p) (hq : 0 < q)
    (h : Axial b p q) : RankTwo b := by
  refine ⟨(p,0),(0,q),?_,?_⟩
  · have := Int.mul_pos (show (0:Int) < p by omega) (show (0:Int) < q by omega)
    simp only [Int.zero_mul, Int.sub_zero]
    omega
  · intro x i j
    simpa using h x i j

theorem background_rank (a : Input) : RankTwo (background a) :=
  axial_rank (Nat.succ_pos _) (Nat.succ_pos _) (background_axial a)

def determinant (a c : Site) := a.1 * c.2 - a.2 * c.1

theorem basis_axial {b : Field} {a c : Site}
    (h : ∀ (x : Site) (i j : Int),
      b (x.1 + i * a.1 + j * c.1, x.2 + i * a.2 + j * c.2) = b x) :
    Axial b (determinant a c).natAbs (determinant a c).natAbs := by
  intro x i j
  have he : ∃ k : Int, (↑(determinant a c).natAbs : Int) = k * determinant a c := by
    by_cases h0 : 0 ≤ determinant a c
    · exact ⟨1, by omega⟩
    · exact ⟨-1, by omega⟩
  obtain ⟨k,hk⟩ := he
  rw [hk]
  let r := k * (i * c.2 - j * c.1)
  let s := k * (j * a.1 - i * a.2)
  have ex : x.1 + i * (k * determinant a c) = x.1 + r * a.1 + s * c.1 := by
    unfold r s determinant
    grind
  have ey : x.2 + j * (k * determinant a c) = x.2 + r * a.2 + s * c.2 := by
    unfold r s determinant
    grind
  rw [ex,ey]
  exact h x r s

theorem residue_lt (z : Int) {p : Nat} (hp : 0 < p) : residue z p < p := by
  have ha := Int.emod_lt_of_pos z (show (0:Int) < p by omega)
  unfold residue
  omega

theorem residue_expand (z : Int) {p : Nat} (hp : 0 < p) :
    (↑(residue z p) : Int) + (z / (p:Int)) * (p:Int) = z := by
  unfold residue
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)), Int.mul_comm, Int.emod_add_mul_ediv]

theorem Axial.reduce {b : Field} {p q : Nat} (h : Axial b p q)
    (hp : 0 < p) (hq : 0 < q) (x : Site) :
    b (residue x.1 p, residue x.2 q) = b x := by
  have e := h (residue x.1 p, residue x.2 q) (x.1 / p) (x.2 / q)
  simp only [residue_expand _ hp, residue_expand _ hq] at e
  exact e.symm

def sample (b : Field) (m n : Nat) : Input :=
  (m,n,List.ofFn (fun i : Fin (m+1) => List.ofFn (fun j : Fin (n+1) => b (i.val,j.val))))

theorem decode_sample {b : Field} {m n : Nat}
    (hb : Stable b) (h : Axial b (m+1) (n+1)) :
    background (sample b m n) = b := by
  funext x
  have hi := residue_lt x.1 (Nat.succ_pos m)
  have hj := residue_lt x.2 (Nat.succ_pos n)
  simp only [background, sample, width, height, List.getD_eq_getElem?_getD,
    List.getElem?_ofFn, hi, hj, ↓reduceDIte, Option.getD_some]
  rw [h.reduce (Nat.succ_pos m) (Nat.succ_pos n) x, Nat.mod_eq_of_lt (by have := hb x; omega)]

theorem full_coverage (b : Field) :
    Stable b ∧ RankTwo b ↔ ∃ a : Input, background a = b := by
  constructor
  · rintro ⟨hb,a,c,hd,h⟩
    have hh := basis_axial (a:=a) (c:=c) h
    have hp : (determinant a c).natAbs > 0 := by unfold determinant; omega
    let m := (determinant a c).natAbs - 1
    have eq : (determinant a c).natAbs = m+1 := by unfold m; omega
    rw [eq] at hh
    exact ⟨sample b m m, decode_sample hb hh⟩
  · rintro ⟨a,rfl⟩
    exact ⟨background_stable a,background_rank a⟩
end Arena
