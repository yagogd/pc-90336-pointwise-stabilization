import Arena.Envelope
namespace Arena

/-- Cost of propagating an upper bound over r edges when a local floor L-B is known. -/
def gapCost : Nat → Nat → Nat → Nat
  | 0, _, m => m
  | r+1, B, m => gapCost r B (4*m+3+3*B)

theorem gapCost_ge (r B m : Nat) : m ≤ gapCost r B m := by
  induction r generalizing m with
  | zero => exact Nat.le_refl _
  | succ r ih =>
    rw [gapCost]
    exact Nat.le_trans (by omega : m ≤ 4*m+3+3*B) (ih _)

theorem gap_step {b v : Field} {L B m : Nat} {x y : Site} (hv : Stabilizer b v)
    (hy : Adj x y) (floor : ∀ z, Adj x z → L ≤ v z + B)
    (hx : v x ≤ L + m) : v y ≤ L + (4*m+3+3*B) := by
  have he := floor (E x) (Or.inl rfl)
  have hw := floor (W x) (Or.inr (Or.inl rfl))
  have hn := floor (N x) (Or.inr (Or.inr (Or.inl rfl)))
  have hs := floor (S x) (Or.inr (Or.inr (Or.inr rfl)))
  have h := hv x
  unfold incoming at h
  rcases hy with rfl | rfl | rfl | rfl <;> omega

theorem gap_path {b v : Field} {L B : Nat} (hv : Stabilizer b v) (r m : Nat)
    (floor : ∀ z, radius z ≤ r+1 → L ≤ v z + B)
    (x : Site) (hr : radius x ≤ r) (hx : v x ≤ L + m) :
    v O ≤ L + gapCost r B m := by
  induction r generalizing x m with
  | zero =>
    unfold radius at hr
    have eq : x = O := by apply Prod.ext <;> simp only [O] <;> omega
    subst x
    exact hx
  | succ r ih =>
    by_cases h : x = O
    · subst x
      exact Nat.le_trans hx (Nat.add_le_add_left (gapCost_ge _ _ _) L)
    obtain ⟨y,e,hy⟩ := closer h
    have hn := gap_step hv e (fun z edge => floor z (by have := radius_adj edge; omega)) hx
    rw [gapCost]
    exact ih _ (fun z hz => floor z (by omega)) y (by omega) hn

/-- Effective constant for regularized profiles, independent of any explosion hypothesis. -/
def localFloorCost (p q T : Nat) := T * ((p+q+1)+(p+q))
def regularGradient (p q T : Nat) :=
  gapCost (p+q) (localFloorCost p q T) 0 + localFloorCost p q T

def Lipschitz (w : Field) (D : Nat) : Prop := ∀ x y, Adj x y → w x ≤ w y + D

private theorem gradient_center {b w : Field} {p q T : Nat} (hp : 0 < p) (hq : 0 < q)
    (per : Axial b p q) (hw : Stabilizer b w)
    (hreg : ∀ x z, Period b z → w x ≤ w (shift x z) + T * radius z)
    (y : Site) (ey : Adj O y) :
    w O ≤ w y + regularGradient p q T := by
  obtain ⟨r,hr,hmin⟩ := min_at (fun r => radius r ≤ p+q) w O (by simp [O,radius])
  have lows : ∀ x, radius x ≤ p+q+1 → w r ≤ w x + localFloorCost p q T := by
    intro x hx
    obtain ⟨a,z,ha,hz,eq⟩ := per.representative hp hq x
    have hl := hmin a ha
    have lower := hreg a z hz
    rw [← eq] at lower
    have bound : radius z ≤ (p+q+1)+(p+q) := by
      unfold radius at ha hx ⊢
      rw [eq] at hx
      simp only [shift] at hx
      omega
    have hm := Nat.mul_le_mul_left T bound
    unfold localFloorCost
    omega
  have high := gap_path hw (p+q) 0 lows r hr (by omega)
  have hy : radius y ≤ p+q+1 := by
    have hs := radius_adj ey
    simp [O,radius] at hs
    unfold radius
    omega
  have low := lows y hy
  unfold regularGradient
  omega

theorem Regular.lipschitz {b w : Field} {p q T : Nat} (h : Regular b T w)
    (hp : 0 < p) (hq : 0 < q) (per : Axial b p q) (hw : Stabilizer b w) :
    Lipschitz w (regularGradient p q T) := by
  intro x y he
  let c : Field := fun z => b (shift z x)
  let v : Field := fun z => w (shift z x)
  have hper : Axial c p q := by
    intro z i j
    let d : Site := (i * (p:Int), j * (q:Int))
    change b (shift (shift z d) x) = b (shift z x)
    rw [shift_assoc,shift_comm d x,← shift_assoc]
    exact per _ i j
  have hv : Stabilizer c v := by
    intro z
    unfold c v
    rw [shift_inc]
    exact hw _
  have preg : Regular c T v := by
    intro z t ht
    have pt : Period b t := by
      intro a
      let k : Site := (a.1-x.1,a.2-x.2)
      have eq : shift k x = a := by simp [k,shift]
      have hp' := ht k
      unfold c at hp'
      rwa [shift_assoc,shift_comm t x,← shift_assoc,eq] at hp'
    unfold v
    rw [shift_assoc,shift_comm t x,← shift_assoc]
    exact h _ _ pt
  have h0 := gradient_center hp hq hper hv preg
  rcases he with rfl | rfl | rfl | rfl
  · simpa [v,O,shift,E,Int.add_comm] using h0 (E O) (.inl rfl)
  · simpa [v,O,shift,W,Int.sub_eq_add_neg,Int.add_comm] using h0 (W O) (.inr (.inl rfl))
  · simpa [v,O,shift,N,Int.add_comm] using h0 (N O) (.inr (.inr (.inl rfl)))
  · simpa [v,O,shift,S,Int.sub_eq_add_neg,Int.add_comm] using h0 (S O) (.inr (.inr (.inr rfl)))

/-- The qualitative shape estimate sufficient for Levine. Only the original origin is used. -/
def Growth (w : Field) (R C : Nat) : Prop := ∀ x, w O ≤ w x + R * radius x + C
def BoundedField (v : Field) : Prop := ∃ M, ∀ x, v x ≤ M
def RegularGrowth (b : Field) (D R C : Nat) : Prop :=
  ∀ w, Stabilizer b w → BoundedField w → Lipschitz w D → Growth w R C

def returnCost (R C : Nat) := gapCost C (R*(C+1)+C) 0

/-- Return from the regularized envelope, without guessing where the original
field takes its global extremum. No assertion about a limiting slope is needed. -/
theorem Envelope.return_bound {b v w : Field} {R C : Nat} (h : Envelope b v (R+1) w)
    (hv : Stabilizer b v) (grow : Growth w R C) :
    v O ≤ w O + returnCost R C := by
  obtain ⟨z,_,he⟩ := h.1 O
  rw [O_shift, Nat.add_mul,Nat.one_mul] at he
  have h0 := grow z
  have hz := h.le z
  have small : radius z ≤ C := by omega
  have floor : ∀ x, radius x ≤ C+1 → w O ≤ v x + (R*(C+1)+C) := by
    intro x hx
    have := Nat.mul_le_mul_left R hx
    have := grow x
    have := h.le x
    omega
  exact gap_path hv C 0 floor z small (by omega)

theorem regular_to_growth {b : Field} {p q R C : Nat}
    (hp : 0 < p) (hq : 0 < q) (per : Axial b p q) (hb : Stable b)
    (test : RegularGrowth b (regularGradient p q (R+1)) R C) :
    ∀ v, Stabilizer b v → Growth v R (C + returnCost R C) := by
  intro v hv x
  let u : Field := fun y => min (v y) (v O)
  have hu : Stabilizer b u := stab_truncate hv (v O) (fun y _ => hb y)
  obtain ⟨w,env⟩ := exists_envelope b u (R+1)
  have hw := env.stabilizes hu
  have low := test w hw ⟨v O,env.bounded (fun y => Nat.min_le_right _ _)⟩
    (env.regular.lipschitz hp hq per hw)
  have high := env.return_bound hu low
  have hx := low x
  have hem := env.le x
  simp only [u,Nat.min_self] at high hem
  omega

theorem regular_to_drop {b : Field} {p q R C : Nat}
    (hp : 0 < p) (hq : 0 < q) (per : Axial b p q) (hb : Stable b)
    (test : RegularGrowth b (regularGradient p q (R+1)) R C) :
    DropBound b O (R + C + returnCost R C) := by
  intro v hv y ey
  have h := regular_to_growth hp hq per hb test v hv y
  have e : radius y = 1 := by
    rcases ey with rfl|rfl|rfl|rfl <;> decide
  rw [e,Nat.mul_one] at h
  omega

end Arena
