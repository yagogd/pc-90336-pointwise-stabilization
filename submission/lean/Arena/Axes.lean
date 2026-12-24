import Arena.Lists

/-!
A four-direction reduction. The bound is needed only at four displacements of the
regularized profiles. The universal quantifier over profiles is still infinite.
-/
namespace Arena

theorem Lipschitz.radial {w : Field} {D : Nat} (h : Lipschitz w D) (x : Site) :
    w O ≤ w x + D * radius x := by
  suffices hh : ∀ r y, radius y = r → w O ≤ w y + D * r from hh _ _ rfl
  intro r
  induction r with
  | zero =>
    intro y hy
    unfold radius at hy
    have e : y = O := by apply Prod.ext <;> simp only [O] <;> omega
    subst y
    omega
  | succ r ih =>
    intro y hy
    obtain ⟨z,ey,hz⟩ := closer (x:=y) (by intro eq; subst y; simp [radius,O] at hy)
    have hw := ih z (by omega)
    have := h z y ey.symm
    rw [Nat.mul_succ]
    omega

theorem growth_iff_explosive {b : Field} {p q : Nat} (hp : 0 < p) (hq : 0 < q)
    (per : Axial b p q) (hb : Stable b) :
    Explosive b ↔ ∃ R C, RegularGrowth b (regularGradient p q (R+1)) R C := by
  constructor
  · intro h
    obtain ⟨D,hD⟩ := (explosive_iff_gradient hp hq per hb).mp h
    refine ⟨D,0,fun w hw _ _ x => ?_⟩
    have hL : Lipschitz w D := fun x => hD x w hw
    exact hL.radial x
  · rintro ⟨R,C,h⟩
    exact (explosive_iff_drop hb).mpr ⟨_,regular_to_drop hp hq per hb h⟩

def Axis (k : Nat) (y : Site) : Prop :=
  y = (↑k,0) ∨ y = (-(k:Int),0) ∨ y = (0,↑k) ∨ y = (0,-(k:Int))

theorem Axis.rad {k : Nat} {y : Site} (e : Axis k y) : radius y = k := by
  rcases e with rfl|rfl|rfl|rfl <;> simp [radius]

def squarePeriod (p q n : Nat) := (n+1)*p*q

theorem axis_period {b : Field} {p q n : Nat} (per : Axial b p q)
    {y : Site} (h : Axis (squarePeriod p q n) y) : Period b y := by
  have ep : (↑(squarePeriod p q n):Int) = (((n:Int)+1)*q)*p := by
    simp only [squarePeriod,Int.natCast_mul,Int.natCast_add,Int.natCast_one]
    grind
  have eq : (↑(squarePeriod p q n):Int) = (((n:Int)+1)*p)*q := by simp [squarePeriod]
  rcases h with rfl|rfl|rfl|rfl
  · rw [ep]; simpa using per.period (((n:Int)+1)*q) 0
  · rw [ep]; simpa [Int.neg_mul] using per.period (-(((n:Int)+1)*q)) 0
  · rw [eq]; simpa using per.period 0 (((n:Int)+1)*p)
  · rw [eq]; simpa [Int.neg_mul] using per.period 0 (-(((n:Int)+1)*p))

theorem Period.minus {b : Field} {z : Site} (p : Period b z) : Period b (-z.1,-z.2) := by
  intro x
  have h := p (shift x (-z.1,-z.2))
  rw [shift_assoc] at h
  have e : shift (-z.1,-z.2) z = O := by simp [shift,O]; omega
  rwa [e,shift_O,eq_comm] at h

theorem long_has_axis (z : Site) (k : Nat) (h : 2*k < radius z) :
    ∃ y, Axis k y ∧ radius (shift (-y.1,-y.2) z) + k = radius z := by
  unfold radius at h
  by_cases a : (k:Int) ≤ z.1
  · exact ⟨(k,0),.inl rfl,by simp only [radius,shift]; omega⟩
  by_cases c : z.1 ≤ -(k:Int)
  · exact ⟨(-(k:Int),0),.inr (.inl rfl),by simp only [radius,shift]; omega⟩
  by_cases d : (k:Int) ≤ z.2
  · exact ⟨(0,k),.inr (.inr (.inl rfl)),by simp only [radius,shift]; omega⟩
  exact ⟨(0,-(k:Int)),.inr (.inr (.inr rfl)),by simp only [radius,shift]; omega⟩

def AxisGap (b : Field) (T k : Nat) : Prop :=
  ∀ w, Stabilizer b w → BoundedField w → Regular b T w →
    ∀ y, Axis k y → w O < w y + T*k

theorem Envelope.short_of_gap {b v w : Field} {T p q n : Nat}
    (env : Envelope b v T w) (per : Axial b p q)
    (gap : ∀ y, Axis (squarePeriod p q n) y → w O < w y + T * squarePeriod p q n) :
    ∃ z, radius z ≤ 2 * squarePeriod p q n ∧ v z ≤ w O := by
  let k := squarePeriod p q n
  obtain ⟨z,hz,he⟩ := env.1 O
  rw [O_shift] at he
  refine ⟨z,?_,by omega⟩
  apply Nat.le_of_not_gt
  intro gt
  obtain ⟨y,ey,e⟩ := long_has_axis z k gt
  have py := axis_period per ey
  have h := env.2 y _ (py.minus.plus hz)
  have cancel : shift y (shift (-y.1,-y.2) z) = z := by
    rw [← shift_assoc,show shift y (-y.1,-y.2) = O by simp [shift,O]; omega,O_shift]
  rw [cancel] at h
  have hl : w O < w y + T*k := gap y ey
  have hm := congrArg (fun r => T*r) e
  simp only [Nat.mul_add] at hm
  omega

def axisCost (p q T k : Nat) : Nat :=
  let D := regularGradient p q T
  gapCost (2*k) (D * (2*k+1)) 0 + D

theorem gap_to_drop {b : Field} {p q T n : Nat} (hp : 0 < p) (hq : 0 < q)
    (per : Axial b p q) (hb : Stable b) (h : AxisGap b T (squarePeriod p q n)) :
    DropBound b O (axisCost p q T (squarePeriod p q n)) := by
  intro v hv y ey
  let k := squarePeriod p q n
  let D := regularGradient p q T
  let u : Field := fun x => min (v x) (v O)
  have hu : Stabilizer b u := stab_truncate hv (v O) (fun x _ => hb x)
  obtain ⟨w,env⟩ := exists_envelope b u T
  have hw := env.stabilizes hu
  have hl : Lipschitz w D := env.regular.lipschitz hp hq per hw
  have g := h w hw ⟨v O,env.bounded (fun x => Nat.min_le_right _ _)⟩ env.regular
  obtain ⟨z,r,low⟩ := env.short_of_gap per g
  have floor : ∀ x, radius x ≤ 2*k+1 → w O ≤ u x + D*(2*k+1) := by
    intro x hx
    have := hl.radial x
    have := env.le x
    have := Nat.mul_le_mul_left D hx
    omega
  have high := gap_path hu (2*k) 0 floor z r (by omega)
  have hy := hl O y ey
  have le := env.le y
  simp only [u,Nat.min_self] at high le
  change v O ≤ v y + (gapCost (2*k) (D*(2*k+1)) 0 + D)
  omega

/-- A necessary and sufficient test in terms of strict inequalities on four axes.
Quantifiers over the scale and the bounded regularized fields still require elimination. -/
theorem four_axes {b : Field} {p q : Nat} (hp : 0 < p) (hq : 0 < q)
    (per : Axial b p q) (hb : Stable b) :
    Explosive b ↔ ∃ T n, AxisGap b T (squarePeriod p q n) := by
  constructor
  · intro he
    obtain ⟨D,hD⟩ := (explosive_iff_gradient hp hq per hb).mp he
    refine ⟨D+1,0,?_⟩
    intro w hw _ _ y ey
    have hl : Lipschitz w D := fun x => hD x w hw
    have hl' := hl.radial y
    rw [ey.rad] at hl'
    have hpos : 0 < squarePeriod p q 0 := Nat.mul_pos (Nat.mul_pos (by decide) hp) hq
    rw [Nat.add_mul,Nat.one_mul]
    omega
  · rintro ⟨T,n,h⟩
    exact (explosive_iff_drop hb).mpr ⟨_,gap_to_drop hp hq per hb h⟩

end Arena
