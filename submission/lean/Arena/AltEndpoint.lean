import Arena.AltShadow

/-! Reduction to an endpoint on one finite band. The normalised shadow
has a fixed denominator and a fixed finite set of possible values on the
original torus, even when the remaining data vary with the band. -/
namespace Arena.Alt.Face
open Arena.Slope

variable {f : Face} {b : Field} {D W w r : Nat} {c : f.Rates b D}

def shadowBound (c : f.Rates b D) : Nat := c.den.natAbs * (2 * f.spread D)

def Witness (c : f.Rates b D) (i : Int × Signed) (r : Nat) : Prop :=
  f.m = 0 ∧ (i.1 = c.left ∨ i.1 = c.right) ∧ c.den*f.lo < i.1 ∧ i.1 < c.den*f.hi ∧
  Affine f.p f.q (times i.1 f.indexY) i.2 ∧
  (∀ x ∈ residuesBox f.p f.q, (i.2 x).natAbs ≤ shadowBound c) ∧
  f.BandAt b D r (fun x => ceil c.den (i.2 x)) ∧
  ∃ F, Affine f.p f.q (times i.1 f.indexY) F ∧ (∀ x, i.2 x ≤ F x) ∧ (∃ x, i.2 x = F x) ∧
    f.Perturb b F c.den (fun _ => True) 1 ∧ f.Perturb b F c.den (fun x => i.2 x < F x) (-1)

namespace Match
variable {A : f.Columns b D W w} (M : Match c A)

theorem rounded_bound (x : Site) (hx : x ∈ residuesBox f.p f.q) :
    (M.rounded true x).natAbs ≤ shadowBound c := by
  have rep : repOf f.p f.q x = x := congrArg Subtype.val (cell_rep f.hp f.hq ⟨x,hx⟩)
  have ex : f.pt x 0 0 = x := (f.pt_base x).trans rep
  have ez := f.Z_pt x 0 0
  have ey := f.Y_pt x 0 0
  rw [ex] at ez ey
  have eo : M.offset true O = 0 := by rw [offset,Int.sub_self]
  have up := M.offset_close true x O
  have lo := M.offset_close true O x
  let L : Int := 2*↑(f.spread D)
  have bd : (shadowBound c:Int) = c.den*L := by
    have := c.den_pos
    rw [shadowBound,Int.natCast_mul,show (c.den.natAbs:Int) = c.den by omega]
    unfold L
    rw [show ((2*f.spread D:Nat):Int) = 2*↑(f.spread D) by omega]
  have hu := Int.mul_le_mul_of_nonneg_left (show M.offset true x ≤ M.d*L by
    unfold L; omega) (Int.le_of_lt c.den_pos)
  have hl := Int.mul_le_mul_of_nonneg_left (show -(M.d*L) ≤ M.offset true x by
    unfold L; omega) (Int.le_of_lt c.den_pos)
  rw [Int.mul_left_comm c.den M.d,←bd] at hu
  rw [Int.mul_neg,Int.mul_left_comm c.den M.d,←bd,←Int.mul_neg] at hl
  have h := ceil_mono M.den hu
  have j := ceil_mono M.den hl
  rw [ceil_exact M.den] at h j
  rw [rounded,rescale,profile,ez,ey,Int.mul_zero,Int.mul_zero,Int.zero_add,Int.zero_add]
  omega

theorem scaled_between {e : Int} (eq : c.den*M.a = M.d*e) :
    c.den*f.lo < e ∧ e < c.den*f.hi := by
  have l := Int.mul_lt_mul_of_pos_left M.lo c.den_pos
  have h := Int.mul_lt_mul_of_pos_left M.hi c.den_pos
  rw [eq,Int.mul_left_comm c.den M.d] at l h
  constructor
  · apply Int.lt_of_not_ge
    intro n
    have := Int.mul_le_mul_of_nonneg_left n (Int.le_of_lt M.den)
    omega
  · apply Int.lt_of_not_ge
    intro n
    have := Int.mul_le_mul_of_nonneg_left n (Int.le_of_lt M.den)
    omega

theorem endpoint (per : Axial b f.p f.q) (wide : 2*r ≤ w)
    (pos : f.Perturb b (M.profile false) M.d (fun _ => True) 1)
    (neg : f.Perturb b (M.profile false) M.d M.Q (-1)) :
    f.ViolationD c ∨ ∃ i, Witness c i r := by
  have main (endcase : f.Special c M.vector M.d ∨
      f.Perturb b (M.profile false) M.d (fun _ => True) (-1)) : f.ViolationD c := by
    refine ⟨M.vector,M.profile false,M.d,M.den,M.affine false,M.vector_t,
      by rw [M.vector_s]; exact M.lo,by rw [M.vector_s]; exact M.hi,pos,?_⟩
    exact endcase.imp_right Or.inl
  by_cases full : ∀ x, M.Q x
  · exact Or.inl (main (Or.inr (neg.restrict (fun x _ => full x))))
  have ex : ∃ x, ¬ M.Q x := by
    apply Classical.byContradiction
    intro no
    exact full (fun x => Classical.byContradiction (fun h => no ⟨x,h⟩))
  obtain ⟨x,hx⟩ := ex
  have hm := (M.noQ hx).1
  obtain ⟨low,high⟩ := M.interval hx
  by_cases inside : M.d*c.left < c.den*M.a ∧ c.den*M.a < M.d*c.right
  · apply Or.inl
    apply main
    exact Or.inl ⟨hm,Or.inr (by rwa [M.vector_s])⟩
  have ex : ∃ e, (e = c.left ∨ e = c.right) ∧ c.den*M.a = M.d*e := by
    by_cases h : c.den*M.a = M.d*c.left
    · exact ⟨c.left,Or.inl rfl,h⟩
    exact ⟨c.right,Or.inr rfl,by omega⟩
  obtain ⟨e,he,eq⟩ := ex
  obtain ⟨lo,hi⟩ := M.scaled_between eq
  exact Or.inr ⟨(e,M.rounded true),hm,he,lo,hi,M.rounded_affine hm eq true,
    M.rounded_bound,M.rounded_band per hx wide,M.rounded false,M.rounded_affine hm eq false,
    M.rounded_le,⟨x,M.rounded_hit hx⟩,M.rounded_pos pos,M.rounded_neg neg⟩

end Match
end Arena.Alt.Face
