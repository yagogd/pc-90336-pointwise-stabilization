import Arena.AltFace

/-! Rounding upward respects every integer lower edge bound, as well
as all integral shifts of an affine profile. -/
namespace Arena.Alt.Face
open Arena.Slope

variable {d k a b n : Int}

theorem ceil_step (hd : 0 < d) (h : d*n ≤ b-a) : n ≤ ceil d b - ceil d a := by
  have := round_step (a:= -b) (b:= -a) hd (show d*n ≤ -a - -b by omega)
  unfold ceil; omega

theorem ceil_mono (hd : 0 < d) (h : a ≤ b) : ceil d a ≤ ceil d b := by
  have := ceil_step (a:=a) (b:=b) hd (show d*0 ≤ b-a by omega)
  omega

theorem ceil_shift (hd : 0 < d) (a t : Int) :
    ceil d (a+d*t) = ceil d a + t := by
  have := ceil_step (a:=a) (b:=a+d*t) hd (show d*t ≤ a+d*t-a by omega)
  have := ceil_step (a:=a+d*t) (b:=a) hd
    (show d*(-t) ≤ a-(a+d*t) by rw [Int.mul_neg]; omega)
  omega

theorem ceil_exact (hd : 0 < d) (t : Int) : ceil d (d*t) = t := by
  simpa [ceil] using ceil_shift hd 0 t

theorem ceil_iff (hd : 0 < d) : ceil d a ≤ n ↔ a ≤ d*n := by
  unfold ceil
  constructor
  · intro h
    have := (Int.le_ediv_iff_mul_le hd).mp (show -n ≤ -a/d by omega)
    rw [Int.neg_mul,Int.mul_comm] at this
    omega
  · intro h
    have := (Int.le_ediv_iff_mul_le hd).mpr (show (-n)*d ≤ -a by
      rw [Int.neg_mul,Int.mul_comm]; omega)
    omega

theorem ceil_twice (hd : 0 < d) (hk : 0 < k) (a : Int) :
    ceil k (ceil d (k*a)) = ceil d a := by
  have e (n : Int) : ceil k (ceil d (k*a)) ≤ n ↔ ceil d a ≤ n := by
    rw [ceil_iff hk,ceil_iff hd,ceil_iff hd,Int.mul_left_comm d k]
    constructor
    · intro h
      apply Int.le_of_not_gt
      intro bad
      have := Int.mul_lt_mul_of_pos_left bad hk
      omega
    exact fun h => Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt hk)
  exact Int.le_antisymm ((e _).mpr (Int.le_refl _)) ((e _).mp (Int.le_refl _))

def rescale (d k : Int) (F : Signed) (x : Site) := ceil d (k*F x)

variable {f : Face} {b : Field} {F : Signed} {P Q : Site → Prop} {σ : Int}

theorem Perturb.restrict (h : f.Perturb b F d P σ) (sub : ∀ x, Q x → P x) :
    f.Perturb b F d Q σ := by
  obtain ⟨l,u,j,per,val,fit,rest⟩ := h
  exact ⟨l,u,j,per,fun x hx => val x (sub x hx),fit,rest⟩

theorem Perturb.rescale (h : f.Perturb b F d P σ) (hd : 0 < d) (hk : 0 < k) :
    f.Perturb b (Face.rescale d k F) k P σ := by
  obtain ⟨l,u,j,per,val,fit,rest⟩ := h
  refine ⟨l,u,j,per,val,?_,rest⟩
  intro x y he
  have h := (fit.scale (Int.le_of_lt hk)) x y he
  rw [Int.mul_assoc,Int.mul_left_comm] at h
  exact ceil_step hd h

end Arena.Alt.Face
