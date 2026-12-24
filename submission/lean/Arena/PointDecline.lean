import Arena.PointZero
import Arena.TiltAffine

/-!
Interface to the signed slope formalization. A value higher than a prescribed
ceiling is forbidden by definition. For the one-unit improvement it suffices
to exclude contact with that ceiling. The ceiling need not be attained.
-/
namespace Arena.Point

open Arena.Slope

abbrev Zones := Nat → Site → Prop

def Cone (X Y : Site) (r : Nat) (x : Site) : Prop :=
  (r : Int) ≤ projection X x ∧ (r : Int) ≤ projection Y x

def Side (Y : Site) (r : Nat) (x : Site) : Prop := (r : Int) ≤ projection Y x

def Nested (Z : Zones) : Prop := ∀ i j, i ≤ j → ∀ x, Z j x → Z i x

def Lower (Z : Zones) (f : Signed) : Prop :=
  ∃ M : Nat, ∀ x, Z 0 x → -(M : Int) ≤ f x

def Coercive (Z : Zones) (f : Signed) (n : Site) : Prop :=
  ∀ M : Int, Capped (fun x => Z 0 x ∧ f x ≤ M) n

def Ceiling (Z : Zones) (f h : Signed) (r : Nat) (V : Int) : Prop :=
  ∀ x, Z r x → h x - f x ≤ V

def Contact (Z : Zones) (f h : Signed) (r : Nat) (V : Int) (x : Site) : Prop :=
  Z r x ∧ h x - f x = V

structure PhaseData (b c : Field) (p q : Nat) (f : Signed) : Prop where
  hp : 0 < p
  hq : 0 < q
  stable : Stable c
  per : Axial c p q
  residual : ∀ x, res b f x = (c x : Int)

def StepBound (b : Field) (f : Signed) (Z : Zones) (D C A : Nat) : Prop :=
  ∀ h, Held b h → SlopeBound h D → ∀ r V, Ceiling Z f h r V →
    Ceiling Z f h (r+C) (max (V-1) ((A*(r+1) : Nat) : Int))

def Decay (b : Field) (f : Signed) (Z : Zones) (D : Nat) : Prop :=
  ∃ C A : Nat, 0 < C ∧ 0 < A ∧ StepBound b f Z D C A

def Decline (b : Field) (f : Signed) (X Y : Site) (D : Nat) : Prop :=
  Decay b f (Cone X Y) D

def SideDecline (b : Field) (f : Signed) (Y : Site) (D : Nat) : Prop :=
  Decay b f (Side Y) D

def NearBox (X Y : Site) (L : Nat) (x : Site) : Prop :=
  (projection X x).natAbs ≤ L ∧ (projection Y x).natAbs ≤ L

/-- A deep contact forces some contact at distance O(r+1) from the origin. -/
def PushBack (b : Field) (f : Signed) (Z : Zones) (X Y : Site) (D : Nat) : Prop :=
  ∃ C K : Nat, ∀ h, Held b h → SlopeBound h D → ∀ r V, Ceiling Z f h r V →
    ∀ z, Z (r+C) z → Contact Z f h r V z →
    ∃ x, Contact Z f h r V x ∧ NearBox X Y (r+K) x

variable {b c : Field} {f h : Signed} {p q D C A K r : Nat} {n x y z u X Y v : Site}
variable {V : Int} {Z : Zones}

theorem cone_nested (X Y : Site) : Nested (Cone X Y) := by
  intro i j le x hx
  unfold Cone at *
  omega

theorem side_nested (Y : Site) : Nested (Side Y) := by
  intro i j le x hx
  unfold Side at *
  omega

theorem cone_swap (X Y : Site) : Cone X Y = Cone Y X := by
  funext r x
  exact propext and_comm

theorem affine_lower (hp : 0 < p) (hq : 0 < q) (aff : Affine p q v f)
    (pos : ∀ x, Z 0 x → 0 ≤ dot (liftSlope p q v) x) : Lower Z f := by
  obtain ⟨B,hB⟩ := aff.error hp hq
  have large : 1 ≤ (p:Int)*q := by
    have := Int.mul_pos (show (0:Int) < p by omega) (show (0:Int) < q by omega)
    omega
  refine ⟨B,?_⟩
  intro x hx
  have := hB x
  have := pos x hx
  by_cases neg : f x < 0
  · have cmp := Int.mul_le_mul_of_nonneg_right large (show 0 ≤ -f x by omega)
    rw [Int.one_mul,Int.mul_neg] at cmp
    omega
  · omega

theorem affine_coercive (hp : 0 < p) (hq : 0 < q) (aff : Affine p q v f) (a : Nat)
    (gain : ∀ x, Z 0 x → projection n x ≤ (a:Int)*dot (liftSlope p q v) x) :
    Coercive Z f n := by
  obtain ⟨B,hB⟩ := aff.error hp hq
  have ge : 0 ≤ (p:Int)*q := Int.mul_nonneg (by omega) (by omega)
  intro M
  refine ⟨(a:Int)*((p:Int)*q*M+B),?_⟩
  rintro x ⟨hx,le⟩
  have := hB x
  have := Int.mul_le_mul_of_nonneg_left le ge
  exact Int.le_trans (gain x hx) (Int.mul_le_mul_of_nonneg_left (by omega) (by omega))

theorem PhaseData.contact (phase : PhaseData b c p q f)
    (good : Good b h) (ceiling : Ceiling Z f h r V) (here : Contact Z f h r V x)
    (inside : ∀ y, Adj x y → Z r y) : Quota c (Contact Z f h r V) x := by
  have pay (y : Site) (e : Adj x y) :
      h y + (off (Contact Z f h r V) y : Int) ≤ f y + V := by
    have hy := inside y e
    have := ceiling _ hy
    by_cases hit : Contact Z f h r V y
    · simp [off,hit]; omega
    · have ne : h y - f y ≠ V := fun h' => hit ⟨hy,h'⟩
      simp only [off,ite_eq_right hit,Int.natCast_one]; omega
  have := pay (E x) (.inl rfl)
  have := pay (W x) (.inr (.inl rfl))
  have := pay (N x) (.inr (.inr (.inl rfl)))
  have := pay (S x) (.inr (.inr (.inr rfl)))
  have eq := phase.residual x
  have a := good x
  have := here.2
  unfold At at a
  unfold res at eq
  unfold Quota incoming
  omega

theorem PhaseData.corner_quota (phase : PhaseData b c p q f)
    (good : Good b h) (ceiling : Ceiling (Cone X Y) f h r V) :
    InnerQuota c (Contact (Cone X Y) f h r V) X Y r := by
  intro x hx high wide
  apply phase.contact good ceiling hx
  intro y e
  have := projection_step X e.symm
  have := projection_step Y e.symm
  unfold Cone
  omega

theorem PhaseData.side_quota (phase : PhaseData b c p q f)
    (good : Good b h) (ceiling : Ceiling (Side Y) f h r V) :
    ∀ x, Contact (Side Y) f h r V x → (r:Int)+radius Y ≤ projection Y x →
      Quota c (Contact (Side Y) f h r V) x := by
  intro x hx high
  apply phase.contact good ceiling hx
  intro y e
  have := projection_step Y e.symm
  unfold Side
  omega

theorem Coercive.contacts (bound : Coercive Z f n) (nested : Nested Z)
    (upper : Slope.Upper h) (r : Nat) (V : Int) : Capped (Contact Z f h r V) n := by
  obtain ⟨M,hi⟩ := upper
  apply (bound (M-V)).mono
  rintro x ⟨hx,eq⟩
  exact ⟨nested 0 r (Nat.zero_le _) x hx,by have := hi x; omega⟩

private theorem abs_linear {a d s t : Int} (K : Nat)
    (hs : s.natAbs ≤ K) (ht : t.natAbs ≤ K) :
    (a*s-d*t).natAbs ≤ (a.natAbs+d.natAbs)*K := by
  have u := Int.natAbs_sub_le (a*s) (d*t)
  rw [Int.natAbs_mul,Int.natAbs_mul] at u
  rw [Nat.add_mul]
  exact Nat.le_trans u (Nat.add_le_add (Nat.mul_le_mul_left _ hs) (Nat.mul_le_mul_left _ ht))

theorem NearBox.radius_bound (det : determinant X Y ≠ 0) (near : NearBox X Y K x) :
    radius x ≤ (radius X + radius Y)*K := by
  have large : 1 ≤ (determinant X Y).natAbs := by omega
  have l : determinant X Y * x.1 = Y.2 * projection X x - X.2 * projection Y x := by
    unfold projection determinant; grind
  have d : determinant X Y * x.2 = X.1 * projection Y x - Y.1 * projection X x := by
    unfold projection determinant; grind
  have h1 := abs_linear (a:=Y.2) (d:=X.2) K near.1 near.2
  have h2 := abs_linear (a:=X.1) (d:=Y.1) K near.2 near.1
  rw [← l,Int.natAbs_mul,Nat.add_mul] at h1
  rw [← d,Int.natAbs_mul,Nat.add_mul] at h2
  have a := Nat.mul_le_mul_right x.1.natAbs large
  have b := Nat.mul_le_mul_right x.2.natAbs large
  simp only [radius,Nat.add_mul,Nat.one_mul] at a b ⊢
  omega

theorem PushBack.decay (push : PushBack b f Z X Y D)
    (det : determinant X Y ≠ 0) (nested : Nested Z) (lower : Lower Z f) :
    Decay b f Z D := by
  obtain ⟨C,K,send⟩ := push
  obtain ⟨M,low⟩ := lower
  let G := D * (radius X + radius Y)
  let A := G + G*K + M + 1
  have a : 0 < A := Nat.succ_pos _
  refine ⟨C+1,A,Nat.succ_pos _,a,?_⟩
  intro h held slope r V ceil z hz
  have here := nested r _ (by omega) z hz
  have top := ceil _ here
  by_cases hit : h z - f z = V
  · obtain ⟨x,cx,near⟩ := send h held slope r V ceil z
        (nested (r+C) _ (by omega) z hz) ⟨here,hit⟩
    have minx := low x (nested 0 _ (Nat.zero_le _) x cx.1)
    have hx := slope.origin x
    rw [held.2] at hx
    have sz := Nat.mul_le_mul_left D (near.radius_bound det)
    rw [← Nat.mul_assoc] at sz
    change D * radius x ≤ G*(r+K) at sz
    rw [Nat.mul_add] at sz
    have large : G*r ≤ A*r := Nat.mul_le_mul_right r (by unfold A; omega)
    have e := cx.2
    have big : G*K+M ≤ A := by unfold A; omega
    rw [Nat.mul_succ]
    omega
  · omega

/-- The ceiling on the initial cone may be any valid upper bound. -/
theorem StepBound.iterate (step : StepBound b f Z D C A) (nested : Nested Z)
    (held : Held b h) (slope : SlopeBound h D) (ceil : Ceiling Z f h 0 V) (r : Nat) :
    Ceiling Z f h r (max (V - ((r/C : Nat) : Int)) ((A*(r+1) : Nat) : Int)) := by
  let B : Int := (A*(r+1) : Nat)
  have bound (k : Nat) (le : k*C ≤ r) :
      Ceiling Z f h (k*C) (max (V - (k:Int)) B) := by
    induction k with
    | zero =>
      intro x hx
      rw [Nat.zero_mul] at hx
      have := ceil x hx
      omega
    | succ k ih =>
      rw [Nat.succ_mul] at le ⊢
      have prev := ih (by omega)
      have next := step h held slope _ _ prev
      intro x hx
      have now := next x hx
      have big := Nat.mul_le_mul_left A (show k*C+1 ≤ r+1 by omega)
      unfold B at *
      omega
  have done := bound (r/C) (Nat.div_mul_le_self r C)
  exact fun x hx => done x (nested _ r (Nat.div_mul_le_self r C) x hx)

theorem Decay.iterate (decay : Decay b f Z D) (nested : Nested Z) :
    ∃ C A : Nat, 0 < C ∧ 0 < A ∧ ∀ h, Held b h → SlopeBound h D → ∀ V, Ceiling Z f h 0 V →
      ∀ r, Ceiling Z f h r (max (V - ((r/C : Nat) : Int)) ((A*(r+1) : Nat) : Int)) := by
  obtain ⟨C,A,hc,ha,step⟩ := decay
  exact ⟨C,A,hc,ha,fun _ held slope _ ceil r => step.iterate nested held slope ceil r⟩

end Arena.Point
