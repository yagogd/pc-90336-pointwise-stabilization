import Arena.PinWay

/-! When there is no tangent wall, two actual crossings isolate all
possible omissions from the chosen affine layer inside a finite disk.
The disk may depend on the competitor. -/
namespace Arena.Pinned
open Arena.Point Arena.Slope

structure PlainData (H f : Signed) (m : Int) (X Y : Site) (i j M L : Int) (R : Nat) : Prop where
  inside : Inside H f (m+1) X Y i j
  flat : ∀ x, Cone X Y R x → H x = f x + m
  floor : ∀ x, H x < f x + m → projection X x ≤ M ∧ projection Y x ≤ M
  first : Crosses H f m X Y i (M+radius Y+1) L
  second : Crosses H f m Y X j (M+radius X) L
  big : (R:Int) ≤ M
  tall : M+radius X+radius Y+1 ≤ L

variable {b c a : Field} {xs : List (Site × Nat)} {H h f : Signed}
  {p q D J B C R : Nat} {X Y z : Site} {i j A m L M : Int}

theorem PlainData.outside (data : PlainData H f m X Y i j M L R)
    (det : determinant X Y ≠ 0) : ∃ K : Nat, ∀ x, K < radius x → f x + m ≤ H x := by
  let D := i.natAbs+j.natAbs+M.natAbs
  refine ⟨(radius X+radius Y)*D,fun x hx => Int.le_of_not_gt (fun e => ?_)⟩
  have := data.floor x e
  have := data.inside x (by omega)
  apply Nat.not_le_of_lt hx
  apply NearBox.radius_bound det
  unfold NearBox D
  omega

theorem PlainData.raised (data : PlainData H f m X Y i j M L R)
    (phase : PhaseData b c p q f) (det : determinant X Y ≠ 0)
    (one : Way c p q f X Y B) (two : Way c p q f Y X C)
    (sf : SlopeBound f J) (good : Good b H) (phys : Physical b h)
    (le : ∀ x, h x ≤ H x+1) (hit : H z < h z)
    (high : L + armBudget p q Y + armBudget p q X + radius Y + radius X + B + C ≤
      depth X Y z) :
    Raised H h f m X Y i j M (Added H h f m X Y M) ∧
    ∃ K : Nat, ∀ x, K < radius x → H x = f x + m →
      Hit H h x ∨ Added H h f m X Y M x := by
  have large := data.big
  have tall := data.tall
  unfold depth at high
  have top : h z - f z = m+1 := by
    have := data.flat z (by unfold Cone; omega)
    have := le z
    omega
  have left := one.pull phase det sf good phys le top (by omega) data.first
    (by omega) (R:=R) (by omega)
  have right := two.pull phase (det_swap det) sf good phys le top (by omega) data.second
    (by omega) (R:=R) (by omega)
  let P := Crest (fun x => max (H x) (h x)) f (m+1)
  have bar : Wall P X Y i j M := ⟨z,right,.inl left⟩
  constructor
  · apply bar.raised det data.inside _ le
    intro x hx
    exact .here hx (data.floor x hx).1 (data.floor x hx).2
  obtain ⟨s,a,low⟩ := left
  obtain ⟨t,d,low'⟩ := right
  have arc : Arc P X Y i j M := by
    refine ⟨s,t,Reach.trans (y:=z) (a.symm.mono ?_) (d.mono ?_),low,low'⟩
    · exact fun _ h => ⟨h.1,.inr (by have := h.2; omega)⟩
    · exact fun _ h => ⟨h.1,.inl h.2⟩
  let Q (x) := max (H x) (h x) ≤ f x + m
  obtain ⟨K,cut⟩ := arc.bound det (Q:=Q)
    (fun x hx p => by simp only [P,Crest] at p; unfold Q at hx; omega)
    (fun x hx => data.inside x (by unfold Q at hx; omega))
  refine ⟨K,fun x hx eq => ?_⟩
  by_cases e : Hit H h x
  · exact .inl e
  right
  refine ⟨by unfold Hit at e; omega,?_⟩
  rintro ⟨w,wx,wy,path⟩
  exact Nat.not_le_of_lt hx (cut w x wx wy path)

theorem PlainData.patch (data : PlainData H f m X Y i j M L R)
    (phase : PhaseData b c p q f) (det : determinant X Y ≠ 0)
    (one : Way c p q f X Y B) (two : Way c p q f Y X C)
    (sf : SlopeBound f J) (good : Good b H) (phys : Physical b h)
    (le : ∀ x, h x ≤ H x+1) (hit : H z < h z)
    (pins : ∀ x ∈ Finite.sources xs, projection X x ≤ M ∧ projection Y x ≤ M)
    (high : L + armBudget p q Y + armBudget p q X + radius Y + radius X + B + C ≤
      depth X Y z) :
    ∃ U, Patch b xs H h U ∧ (∀ x, U x → H x = f x + m) ∧
      ∃ K : Nat, ∀ x, K < radius x → H x = f x + m → Hit H h x ∨ U x := by
  obtain ⟨r,cut⟩ := data.raised phase det one two sf good phys le hit high
  exact ⟨_,r.patch phase.good pins le,fun x hx => (r.exact x hx).1,cut⟩

#print axioms PlainData.patch
end Arena.Pinned
