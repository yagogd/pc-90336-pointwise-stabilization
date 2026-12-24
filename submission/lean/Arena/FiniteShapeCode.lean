import Arena.FiniteShape

/-! A sectorial height is represented by a slope list, a positive
denominator, and one finite table for its deviation from the rounded
support. Residuals are exact signed fields and have a computable atlas. -/

namespace Arena.Finite

open Slope Alt

abbrev ShapeCode := List Site × Nat × Nat × Nat × Nat × List (Site × Nat)

def shapeOffset (t : ShapeCode) : Signed :=
  unbias t.2.2.2.2.1 (atlasRead t.1 (t.2.1+1) (t.2.2.1+1) t.2.2.2.1 t.2.2.2.2.2)

def shapeRead (V : List Site) (k : Nat) (t : ShapeCode) : Signed :=
  fun x => plane V k x + shapeOffset t x

def shapeN (V : List Site) (t : ShapeCode) := planeNormals V ++ t.1
def shapeP (p k : Nat) (t : ShapeCode) := p*k*(t.2.1+1)
def shapeQ (q k : Nat) (t : ShapeCode) := q*k*(t.2.2.1+1)
def shapeD (V : List Site) (t : ShapeCode) := planeDepth V + t.2.2.2.1 + atlasSize t.1

variable {V ns : List Site} {p q k D : Nat} {b : Field} {z : Site} {h : Signed}

theorem shapeP_pos (hp : 0 < p) (hk : 0 < k) (t : ShapeCode) : 0 < shapeP p k t :=
  Nat.mul_pos (Nat.mul_pos hp hk) (Nat.succ_pos _)

theorem shapeQ_pos (hq : 0 < q) (hk : 0 < k) (t : ShapeCode) : 0 < shapeQ q k t :=
  Nat.mul_pos (Nat.mul_pos hq hk) (Nat.succ_pos _)

theorem Uniform.signed_bound (hf : Uniform ns p q D h) (hp : 0 < p) (hq : 0 < q) :
    ∃ B : Nat, ∀ x, (h x).natAbs ≤ B := by
  obtain ⟨B,hB⟩ := finite_signed_bound h (atlasBound ns p q D)
  refine ⟨B,fun x => ?_⟩
  obtain ⟨y,small,same⟩ := representative ns hp hq D x
  rw [hf x y same]
  have := hB y (by unfold Box; unfold radius at small; omega)
  omega

theorem Uniform.encode (hf : Uniform ns p q D h) (hp : 0 < p) (hq : 0 < q) :
    ∃ M t, h = unbias M (atlasRead ns p q D t) := by
  obtain ⟨M,small⟩ := hf.signed_bound hp hq
  have ave : Atlas ns p q D (bias M h) := hf.map (fun v => (v+M).toNat)
  obtain ⟨t,eq⟩ := ave.to_table hp hq
  refine ⟨M,t,?_⟩
  rw [← eq]
  funext x
  have := small x
  unfold unbias bias
  omega

theorem Shape.encode (a : Shape V k h) : ∃ t, h = shapeRead V k t := by
  obtain ⟨ns,P,Q,D,_,hp,hq,uniform⟩ := a
  obtain ⟨M,t,eq⟩ := uniform.encode hp hq
  refine ⟨(ns,P-1,Q-1,D,M,t),?_⟩
  funext x
  have e := congrFun eq x
  simp only [shapeRead,shapeOffset,Nat.sub_add_cancel hp,Nat.sub_add_cancel hq]
  omega

theorem shapeOffset_uniform (t : ShapeCode) :
    Uniform t.1 (t.2.1+1) (t.2.2.1+1) t.2.2.2.1 (shapeOffset t) :=
  (uniform_read _ _ _ _ _).map (fun n => (n:Int)-t.2.2.2.2.1)

theorem shapeRead_shape (V : List Site) (hk : 0 < k) (t : ShapeCode) :
    Shape V k (shapeRead V k t) := by
  refine ⟨t.1,t.2.1+1,t.2.2.1+1,t.2.2.2.1,hk,Nat.succ_pos _,Nat.succ_pos _,?_⟩
  have eq : (fun x => shapeRead V k t x - plane V k x) = shapeOffset t := by
    funext x; dsimp only [shapeRead]; omega
  rw [eq]
  exact shapeOffset_uniform t

theorem Shape.bounded (a : Shape V k h) : ∃ B : Nat, ∀ x, (h x - plane V k x).natAbs ≤ B := by
  obtain ⟨_,_,_,_,_,hp,hq,hf⟩ := a
  exact hf.signed_bound hp hq

theorem Shape.lower (a : Shape V k h) : ∃ L : Int, ∀ x, L ≤ h x := by
  obtain ⟨B,bd⟩ := a.bounded
  obtain ⟨_,_,_,_,hk,_⟩ := a
  refine ⟨-(B:Int),fun x => ?_⟩
  have nonneg : 0 ≤ plane V k x :=
    Int.ediv_nonneg (support_nonneg _ _) (Int.natCast_nonneg _)
  have := bd x
  omega

theorem shapeRead_step (hp : 0 < p) (hq : 0 < q) (hk : 0 < k)
    (V : List Site) (t : ShapeCode) (hz : radius z = 1) :
    Uniform (shapeN V t) (shapeP p k t) (shapeQ q k t) (shapeD V t)
      (fun x => shapeRead V k t (shift x z) - shapeRead V k t x) := by
  have pp := shapeP_pos hp hk t
  have qq := shapeQ_pos hq hk t
  have sub : planeNormals V ⊆ shapeN V t := List.subset_append_left _ _
  have sup : t.1 ⊆ shapeN V t := List.subset_append_right _ _
  have low := ((plane_step V hk hz).period pp qq
    (Nat.dvd_trans (Nat.dvd_mul_left _ _) (Nat.dvd_mul_right _ _))
    (Nat.dvd_trans (Nat.dvd_mul_left _ _) (Nat.dvd_mul_right _ _))).enlarge sub
    (show planeDepth V ≤ shapeD V t by unfold shapeD; omega)
  have old := (shapeOffset_uniform t).period pp qq (Nat.dvd_mul_left _ _) (Nat.dvd_mul_left _ _)
  have here := old.enlarge sup (show t.2.2.2.1 ≤ shapeD V t by unfold shapeD; omega)
  have there := (old.translate pp qq z).enlarge sup
    (show t.2.2.2.1 + atlasSize t.1 * radius z ≤ shapeD V t by
      rw [hz,Nat.mul_one]; unfold shapeD; omega)
  intro x y he
  have := low x y he
  have := here x y he
  have := there x y he
  simp only [shapeRead] at *
  omega

theorem shapeRead_uniform (hp : 0 < p) (hq : 0 < q) (hk : 0 < k) (per : Axial b p q)
    (V : List Site) (t : ShapeCode) :
    Uniform (shapeN V t) (shapeP p k t) (shapeQ q k t) (shapeD V t)
      (res b (shapeRead V k t)) := by
  intro x y same
  have base := (same.divide (shapeP_pos hp hk t) (shapeQ_pos hq hk t)
    (Nat.dvd_trans (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _))
    (Nat.dvd_trans (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _))).background hp hq per
  have step (z : Site) (hz : radius z = 1) :=
    shapeRead_step hp hq hk V t hz x y same
  have e := step (E O) (by decide)
  have w := step (W O) (by decide)
  have n := step (N O) (by decide)
  have s := step (S O) (by decide)
  simp only [res,E,W,N,S,O,shift,Int.add_zero,Int.zero_add,Int.sub_eq_add_neg] at e w n s ⊢
  omega

end Arena.Finite
