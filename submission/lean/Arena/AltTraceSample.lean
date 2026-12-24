import Arena.AltTraceMasks

/-! The two tables sampled by the finite matching test. -/
namespace Arena.Alt.Trace
open Arena.Point Arena.Slope Arena.Finite

def marked (H : Signed) (B : Region) : Signed := fun x => H x + ((B x).toNat : Int)

def maskTrace (ns V : List Site) (P Q D A : Nat) (rs : Rays) (H : Signed) (B : Region)
    (X : Site) : Signed :=
  sample (names ns rs) V (period P Q rs) (depth D A) (marked H B) X

def ShapeData (ns V : List Site) (P Q D L : Nat) (H : Signed) : Prop :=
  Uniform ns P Q D (fun x => H x - plane V L x)

variable {ns V : List Site} {rs : Rays} {P Q D A L k : Nat} {base B : Region} {X Y : Site}
    {H F V' : Signed}

theorem ShapeData.mark (s : ShapeData ns V P Q D L H) (hp : 0 < P) (hq : 0 < Q)
    (u : Profile ns P Q D A rs B) :
    ShapeData (names ns rs) V (period P Q rs) (period P Q rs) (depth D A) L (marked H B) := by
  intro x y same
  have a := profile_base hp hq s A rs x y same
  dsimp only [marked]
  rw [u x y same]
  dsimp only at a
  omega

theorem maskTrace_cyl (hp : 0 < P) (hq : 0 < Q) (s : ShapeData ns V P Q D L H)
    (u : Profile ns P Q D A rs B) (zero : Null V X) :
    Cyl (times (period P Q rs) X) (maskTrace ns V P Q D A rs H B X) :=
  sample_cyl (period_pos hp hq rs) (s.mark hp hq u) zero

theorem OnBands.outer (h : OnBands H V' X Y) (ne : Exterior (fun x => F x = H x)) :
    OnBands F V' X Y := by
  intro B
  obtain ⟨T,eq⟩ := h B
  obtain ⟨R,agree⟩ := ne
  refine ⟨T+radius X*R+1,?_⟩
  intro x hx high
  have far : R < radius x := by
    apply Nat.lt_of_not_ge
    intro low
    have := Nat.le_trans (dot_radius X x) (Nat.mul_le_mul_left _ low)
    change (projection X x).natAbs ≤ _ at this
    omega
  exact (agree x far).trans (eq _ hx (by omega))

theorem maskTrace_bands (hp : 0 < P) (hq : 0 < Q) (s : ShapeData ns V P Q D L H)
    (u : Profile ns P Q D A rs B) (zero : Null V X) (det : determinant X Y ≠ 0)
    (orth : projection Y X = 0) (tail : Exterior (fun x => F x = marked H B x)) :
    OnBands F (maskTrace ns V P Q D A rs H B X) X Y :=
  (sample_bands (period_pos hp hq rs) (s.mark hp hq u) zero det orth).outer tail

theorem OnBands.along (h : OnBands F V' X Y) (cy : Cyl (times k X) V')
    (pos : 0 < k) (det : determinant X Y ≠ 0) (orth : projection Y X = 0) :
    Along F V' (times k X) := by
  have speed : 0 < projection X (times k X) := by
    rw [show projection X (times k X) = _ from projection_sc X _ _]
    exact Int.mul_pos (by omega) (self_pos (det_nz det))
  intro x
  obtain ⟨T,eq⟩ := h (projection Y x).natAbs
  obtain ⟨N,hN⟩ := far speed x T
  refine ⟨N,?_⟩
  intro j hj
  rw [eq _ (by rw [constant_row orth]) (hN j hj),cy.multiple]

theorem sample_nonnegative (pos : ∀ x, 0 ≤ H x) (ns V : List Site)
    (P Q D A : Nat) (rs : Rays) (B : Region) (X x : Site) :
    0 ≤ maskTrace ns V P Q D A rs H B X x := by
  unfold maskTrace sample marked
  exact Int.add_nonneg (pos _) (Int.natCast_nonneg _)

end Arena.Alt.Trace
