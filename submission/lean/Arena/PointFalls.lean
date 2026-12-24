import Arena.PointWing

/-!
Derive the finite window fall directly, without passing to a
limit of words. The decline estimate is evaluated at the period lattice
point of each cell, avoiding errors in the penetration depth.
-/
namespace Arena.Point

open Arena.Slope

variable {b : Field} {f : Face} {D R W C A κ K r : Nat} {hi : Bool}
    {x : Site} {z y M U V : Int} {h : Signed}

def Loss (C κ r : Nat) (U V : Int) : Prop :=
  ∃ n : Nat, r ≤ κ*n ∧ U + (n:Int) ≤ V + C

theorem Loss.expand {C' κ' : Nat} (h : Loss C κ r U V) (a : C ≤ C') (d : κ ≤ κ') :
    Loss C' κ' r U V := by
  obtain ⟨n,cut,drop⟩ := h
  exact ⟨n,Nat.le_trans cut (Nat.mul_le_mul_right _ d),by omega⟩

theorem Loss.bound (h : Loss C κ r U V) :
    (κ:Int)*U ≤ (κ:Int)*(V+C) - (r:Int) := by
  obtain ⟨n,cut,drop⟩ := h
  have cmp := Int.mul_le_mul_of_nonneg_left drop (show 0 ≤ (κ:Int) by omega)
  rw [Int.mul_add,← Int.natCast_mul] at cmp
  omega

theorem div_cover (r : Nat) (pos : 0 < κ) : r ≤ κ*(r/κ+1) := by
  rw [Nat.mul_succ]
  have := Nat.mod_add_div r κ
  have := Nat.mod_lt r pos
  omega

def Wing.window (w : Wing b D R f hi) (K C κ : Nat) : Prop :=
  0 < κ ∧ ∀ W : Nat, ∃ M₀ : Int, ∀ h M, Held b h → SlopeBound h D → M₀ ≤ M →
    Ceiling w.zone w.g h 0 (M+K) →
    ∀ x, 0 ≤ f.Z x → (f.Y x).natAbs ≤ W → Half hi (f.Y x) →
      Loss C κ (f.Y x).natAbs (h x - f.m * f.Z x - M)
        (max (f.lo*f.Y x) (f.hi*f.Y x))

theorem Wing.window_exists (w : Wing b D R f hi) (K : Nat) :
    ∃ C κ, w.window K C κ := by
  obtain ⟨κ,A,pos,_,dec⟩ := w.decay.iterate w.nested
  let C := K + (w.g O).natAbs + f.spread D + 1
  refine ⟨C,κ,pos,?_⟩
  intro W
  let H := D*f.reach (w.margin W) W + (EndRate f hi).natAbs*W + W + A*(W+1)
  refine ⟨(H:Int),?_⟩
  intro h M held slope big ceil x hz hy half
  have e := EndRate.le f hi (f.Y x)
  by_cases far : (w.margin W:Int) ≤ f.Z x
  · have main := dec h held slope (M+K) ceil _ _ (w.enter half hy far)
    rw [w.value] at main
    have low := Nat.mul_le_mul_left A (show (f.Y x).natAbs+1 ≤ W+1 by omega)
    have loss := Nat.div_le_self (f.Y x).natAbs κ
    have near := (f.pt_close slope x (f.Z x) (f.Y x)).1
    rw [f.point_decomp] at near
    refine ⟨_,div_cover _ pos,?_⟩
    unfold H at big
    unfold C
    omega
  · have small : radius x ≤ f.reach (w.margin W) W := by
      have u := f.pt_radius (w:=w.margin W) (z:=f.Z x) x (by omega) hy
      rwa [f.point_decomp] at u
    have speed := slope.origin x
    rw [held.2] at speed
    have := Nat.mul_le_mul_left D small
    have := Int.mul_nonneg f.nonneg hz
    have loss := Nat.div_le_self (f.Y x).natAbs κ
    have bounded : (EndRate f hi * f.Y x).natAbs ≤ (EndRate f hi).natAbs * W :=
      by rw [Int.natAbs_mul]; exact Nat.mul_le_mul_left _ hy
    refine ⟨_,div_cover _ pos,?_⟩
    unfold H at big
    unfold C
    omega

def MatchRay (f : Face) (h : Signed) (M : Int) : Prop :=
  ∃ j : Int, 0 ≤ j ∧ h (times j f.T) - f.m*j = M

def Follows (e : Entry b D R) (K : Nat) (h : Signed) (M : Int) : Prop :=
  Held b h ∧ SlopeBound h D ∧ (∃ L, ∀ x, L ≤ h x) ∧ MatchRay e.face h M ∧
  ∀ hi, Ceiling (e.wing hi).zone (e.wing hi).g h 0 (M+K)

theorem Entry.falls (e : Entry b D R) (K : Nat)
    (many : ∀ B : Int, ∃ h M, B ≤ M ∧ Follows e K h M) :
    ∃ C κ, e.face.Falls b D C κ := by
  obtain ⟨C₁,k₁,p₁,a⟩ := (e.wing true).window_exists K
  obtain ⟨C₂,k₂,p₂,d⟩ := (e.wing false).window_exists K
  refine ⟨C₁+C₂,k₁+k₂,by omega,?_⟩
  intro W M₀
  obtain ⟨u,upper⟩ := a W
  obtain ⟨l,lower⟩ := d W
  obtain ⟨h,M,big,held,slope,floor,hit,ceil⟩ := many (max M₀ (max u l))
  refine ⟨h,M,held.1,slope,floor,held.2,by omega,hit,?_⟩
  intro x hz hy
  by_cases pos : 0 ≤ e.face.Y x
  · have p := upper h M held slope (by omega) (ceil true) x hz hy pos
    exact (p.expand (Nat.le_add_right C₁ C₂) (Nat.le_add_right k₁ k₂)).bound
  · have p := lower h M held slope (by omega) (ceil false) x hz hy
      (show e.face.Y x ≤ 0 by omega)
    exact (p.expand (Nat.le_add_left C₂ C₁) (Nat.le_add_left k₂ k₁)).bound

theorem Entry.peak_bound (e : Entry b D R) (K : Nat) :
    ∃ B : Nat, ∀ h M, Follows e K h M → M ≤ B := by
  apply Classical.byContradiction
  intro no
  have many (B : Int) : ∃ h M, B ≤ M ∧ Follows e K h M := by
    apply Classical.byContradiction
    intro miss
    apply no
    refine ⟨B.toNat,?_⟩
    intro h M follow
    have : ¬ B ≤ M := fun ge => miss ⟨h,M,ge,follow⟩
    omega
  obtain ⟨_,_,drop⟩ := e.falls K many
  exact e.no (e.face.violationD_of_falls e.per e.rates drop)

end Arena.Point
