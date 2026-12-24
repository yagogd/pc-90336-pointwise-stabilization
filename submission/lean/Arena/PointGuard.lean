import Arena.PointStrongAcross

/-! Local approximations to a corner profile, with finite contact in
any prescribed enlarged quadrant. Neither cutoff is claimed effective. -/
namespace Arena.Pinned

open Arena.Slope Arena.Point

variable {b c a : Field} {xs : List (Site × Nat)} {H g h f : Signed}
  {p q D J R B : Nat} {X Y z v : Site} {i j A k m : Int}

def FinitePeak (b : Field) (f : Signed) (X Y : Site) : Prop :=
  ∀ (A : Int) (m : Int) (r : Nat), ∃ (h : Signed) (K : Nat), Good b h ∧
    (∀ x, radius x ≤ r → h x = f x + m) ∧
    ∀ x, A ≤ depth X Y x → h x ≤ f x + m ∧ (h x = f x + m → radius x ≤ K)

theorem lattice_deep (hp : 0 < p) (hq : 0 < q)
    (det : determinant X Y ≠ 0) (A : Int) :
    ∃ j, A ≤ depth X Y (lattice p q j) := by
  obtain ⟨z,hz⟩ := depth_exists det (max A 0)
  let j : Site := (z.1*q,z.2*p)
  have he : lattice p q j = times ((p:Int)*q) z := by
    apply Prod.ext <;> simp only [lattice,j,times] <;> grind
  have pq : 0 < (p:Int)*q := Int.mul_pos (by omega) (by omega)
  have cmp (t : Site) (ht : max A 0 ≤ projection t z) : A ≤ projection t (lattice p q j) := by
    have := Int.mul_le_mul_of_nonneg_right (show 1 ≤ (p:Int)*q by omega)
      (show 0 ≤ projection t z by omega)
    rw [Int.one_mul] at this
    rw [he]
    change A ≤ dot t _
    rw [dot_times]
    change A ≤ (p:Int)*q*projection t z
    omega
  unfold depth at hz
  exact ⟨j,Int.le_min.mpr ⟨cmp X (by omega), cmp Y (by omega)⟩⟩

theorem Fixed.finitePeak (fixed : Fixed H f m X Y)
    (env : Finite.PinnedEnvelope b (Finite.sources xs) a H)
    (hp : 0 < p) (hq : 0 < q) (per : Axial b p q) (hd : GradientBound b D)
    (det : determinant X Y ≠ 0) (af : Affine p q v f)
    (cost : Coercive (Cone X Y) f X)
    (gap : Gap b f (Cone X Y) Y X D) : FinitePeak b f X Y := by
  obtain ⟨R,fixed⟩ := fixed
  obtain ⟨d,stop⟩ := gap
  intro A n r
  let L : Int := R + d + A.natAbs + (radius X*r : Nat) + (radius Y*r : Nat)
  obtain ⟨j,hj⟩ := lattice_deep hp hq det L
  let z := lattice p q j
  have pz : Period b z := fun x => per x j.1 j.2
  obtain ⟨h,hh,fit⟩ := env.localize (Finite.sourceRadius xs + r + radius z)
  have low := env.major _ hh (by
    intro x hx
    rw [fit x (by have := Finite.sources_bound hx; omega)]
    exact env.ceiling x hx)
  have cone (x) (hx : A ≤ depth X Y x ∨ radius x ≤ r) :
      Cone X Y R (shift x z) ∧ (R:Int)+d ≤ projection X (shift x z) := by
    unfold Cone
    rw [projection_shift,projection_shift]
    change L ≤ depth X Y z at hj
    unfold depth at hj hx
    unfold L at hj
    rcases hx with hx|hx
    · omega
    · have xx : (projection X x).natAbs ≤ radius X*r := dot_bound X x hx
      have yy : (projection Y x).natAbs ≤ radius Y*r := dot_bound Y x hx
      omega
  let u := fun x => h x + -h O
  have held : Held b u := ⟨hh.plus _,by unfold u; omega⟩
  have ceil : Ceiling (Cone X Y) f u R (m-h O) := by
    intro x hx
    have := low x
    have := fixed x hx
    unfold u
    omega
  obtain ⟨B,hB⟩ := stop u held (held.1.local.slope hd) _ _ ceil
  obtain ⟨C,hC⟩ := hh.2
  obtain ⟨M,hM⟩ := cost (C-m)
  let P := A.natAbs + B.natAbs + M.natAbs + (projection X z).natAbs + (projection Y z).natAbs
  refine ⟨_,(radius X+radius Y)*P,((hh.move pz).plus (n-m-dot v j)).1,?_,?_⟩
  · intro x hx
    have hx' : radius (shift x z) ≤ Finite.sourceRadius xs + r + radius z := by
      have := radius_add x z; omega
    have eq : f (shift x z) = f x + dot v j := af x j
    rw [fit _ hx']
    have := fixed _ (cone _ (.inr hx)).1
    omega
  · intro x hx
    obtain ⟨hx',high⟩ := cone x (.inl hx)
    have eq : f (shift x z) = f x + dot v j := af x j
    have := low (shift x z)
    have := fixed _ hx'
    refine ⟨by omega,fun hit => ?_⟩
    have top := hB (shift x z) ⟨⟨hx',by unfold u; omega⟩,high⟩
    have side := hM (shift x z) ⟨cone_nested _ _ 0 R (Nat.zero_le _) _ hx', by
      have := hC (shift x z); omega⟩
    rw [projection_shift] at top side
    apply NearBox.radius_bound det
    unfold NearBox P
    unfold depth at hx
    omega

end Arena.Pinned
