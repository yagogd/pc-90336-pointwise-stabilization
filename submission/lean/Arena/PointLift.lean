import Arena.PointWedge

/-!
Glue a wedge rise into the local closure using two neighbouring phases.
For the simple test, cut by the primary height alone and glue on the
cylinder. The period and the orientation of its level are explicit.
-/
namespace Arena.Point

open Arena.Slope

variable {b : Field} {a f g h F G H L R : Signed} {p q D : Nat}
variable {n x y z u X Y v w t : Site} {I P : Site → Prop} {dual : Bool}

def Guide (b : Field) (f : Signed) (X : Site) : Prop :=
  ∃ g, Local b g ∧ ∀ K : Int, ∃ l : Int, ∀ x, g x ≤ f x+K → l ≤ projection X x

/-- It suffices that the respective slope difference be a positive
rational multiple of the physical normal. -/
theorem affine_guide (hp : 0 < p) (hq : 0 < q)
    (af : Affine p q v f) (ag : Affine p q w g) (real : Local b g)
    {k m : Int} (hk : 0 < k) (hm : 0 < m)
    (parallel : ∀ x, k * (dot (liftSlope p q v) x - dot (liftSlope p q w) x) =
        m * projection X x) : Guide b f X := by
  obtain ⟨A,ba⟩ := af.error hp hq
  obtain ⟨B,bb⟩ := ag.error hp hq
  refine ⟨g,real,?_⟩
  intro K
  let L : Int := -((p:Int)*q*K) - A - B
  refine ⟨min 0 (k*L),?_⟩
  intro x hx
  have cmp := Int.mul_le_mul_of_nonneg_left hx
      (show 0 ≤ (p:Int)*q from Int.mul_nonneg (by omega) (by omega))
  rw [Int.mul_add] at cmp
  have := ba x
  have := bb x
  have l : L ≤ dot (liftSlope p q v) x - dot (liftSlope p q w) x := by unfold L; omega
  have step := Int.mul_le_mul_of_nonneg_left l (Int.le_of_lt hk)
  rw [parallel] at step
  by_cases low : projection X x < 0
  · have e := Int.mul_le_mul_of_nonneg_right (show 1 ≤ m by omega)
        (show 0 ≤ -projection X x by omega)
    rw [Int.one_mul,Int.mul_neg] at e
    omega
  · omega

private theorem lower_guide (h : Guide b f X) (r : Nat) :
    ∃ (g : Signed) (l : Int), Local b g ∧
      (∀ x, radius x ≤ r → g x ≤ f x) ∧ (∀ x, g x ≤ f x → l ≤ projection X x) := by
  obtain ⟨g,loc,co⟩ := h
  obtain ⟨B,hB⟩ := finite_signed_bound (fun x => g x - f x) r
  obtain ⟨l,hl⟩ := co B
  refine ⟨_,l,loc.plus (-(B:Int)),?_,?_⟩
  · intro x hx
    have := hB x (by unfold Box; unfold radius at hx; omega)
    omega
  · intro x hx
    exact hl x (by omega)

theorem local_mask (local' : Local b f) (gx : Guide b f X) (gy : Guide b f Y)
    (supply : WedgeMasks (res b f) P X Y) : Local b (raise f P) := by
  intro r
  obtain ⟨M,sub,cover,quota,away⟩ := supply r
  obtain ⟨g,l,hg,glo,gcut⟩ := lower_guide gx r
  obtain ⟨h,k,hh,hlo,hcut⟩ := lower_guide gy r
  obtain ⟨B,small⟩ := away (min l k)
  have old := local'.join (hg.join hh)
  have new := (good_raise local'.good quota).join (hg.good.join hh.good)
  have outside : ∃ T : Nat, ∀ x, T < radius x →
      max (f x) (max (g x) (h x)) = max (raise f M x) (max (g x) (h x)) := by
    refine ⟨B,?_⟩
    intro x big
    by_cases active : M x
    · have off : ¬ (g x ≤ f x ∧ h x ≤ f x) := by
        rintro ⟨a,d⟩
        have := gcut x a
        have := hcut x d
        have := small x active (by omega) (by omega)
        omega
      rw [raise,flag_one active]
      omega
    · rw [raise,flag_zero active,Int.add_zero]
  have work := old.modify new outside
  obtain ⟨u,hu,fit⟩ := work r
  refine ⟨u,hu,?_⟩
  intro x hx
  rw [fit x hx]
  have := glo x hx
  have := hlo x hx
  by_cases inP : P x
  · simp only [raise,flag_one inP,flag_one (cover x hx inP)]
    omega
  · simp only [raise,flag_zero inP,flag_zero (mt (sub x) inP)]
    omega

theorem local_double (hp : 0 < p) (hq : 0 < q) (det : determinant X Y ≠ 0)
    (real : Local b f) (gx : Guide b f X) (gy : Guide b f Y)
    (step : Up b p q X Y true f g) : Local b g := by
  obtain ⟨I,_,m,rfl⟩ := step
  exact local_mask real gx gy (m.wedge hp hq det)

/-- Boundedness above on the low side of each finite level. -/
def LowCap (p q : Nat) (t : Site) (f : Signed) : Prop :=
  ∀ A : Int, ∃ B : Int, ∀ x, level p q t x ≤ A → f x ≤ B

structure Aligned (p q : Nat) (t Y : Site) : Prop where
  tangent : projection Y (lattice p q t) = 0
  low : LowCap p q t (projection Y)
  high : ∀ K : Int, ∃ A : Int, ∀ x, A ≤ level p q t x → K < projection Y x

/-- Relate physical projections to levels without assuming a primitive
complement or identifying a quotient with the underlying grid. -/
theorem level_compare (hp : 0 < p) (hq : 0 < q) (aff : Affine p q v f)
    {k m : Int} (slope : ∀ i, k * dot v i = m * determinant t i) :
    ∃ B : Nat, ∀ x, (k * f x - m * level p q t x).natAbs ≤ B := by
  obtain ⟨B,hB⟩ := finite_label hp hq (fun r => k*f r)
  refine ⟨B,?_⟩
  intro x
  rw [aff.expand hp hq x, Int.mul_add, slope, level, Int.add_sub_cancel]
  exact hB x

theorem low_cap (hp : 0 < p) (hq : 0 < q) (aff : Affine p q v f)
    {k m : Int} (hk : 0 < k) (hm : 0 ≤ m)
    (slope : ∀ i, k * dot v i = m * determinant t i) : LowCap p q t f := by
  obtain ⟨B,hB⟩ := level_compare hp hq aff slope
  intro A
  refine ⟨max 0 (m*A+B),?_⟩
  intro x hx
  have := hB x
  have := Int.mul_le_mul_of_nonneg_left hx hm
  by_cases pos : 0 ≤ f x
  · have e := Int.mul_le_mul_of_nonneg_right (show 1 ≤ k by omega) pos
    rw [Int.one_mul] at e
    omega
  · omega

theorem aligned_of_slope (hp : 0 < p) (hq : 0 < q)
    {k m : Int} (hk : 0 < k) (hm : 0 < m)
    (slope : ∀ i, k * dot (fullSlope p q Y) i = m * determinant t i) :
    Aligned p q t Y := by
  have aff : Affine p q (fullSlope p q Y) (projection Y) := affine_dot p q Y
  obtain ⟨B,hB⟩ := level_compare hp hq aff slope
  refine ⟨?_,low_cap hp hq aff hk (Int.le_of_lt hm) slope,?_⟩
  · have e := slope t
    rw [show determinant t t = 0 by simp [determinant,Int.mul_comm],Int.mul_zero] at e
    have orth := (Int.mul_eq_zero.mp e).resolve_left (Int.ne_of_gt hk)
    rw [aff.at_lattice,orth]
    simp [projection,O]
  · intro K
    refine ⟨max 0 (k*K+B+1),?_⟩
    intro x hx
    have := hB x
    have e := Int.mul_le_mul_of_nonneg_right (show 1 ≤ m by omega)
      (show 0 ≤ level p q t x by omega)
    rw [Int.one_mul] at e
    apply Int.lt_of_not_ge
    intro le
    have := Int.mul_le_mul_of_nonneg_left le (Int.le_of_lt hk)
    omega

theorem band_rise (hp : 0 < p) (hq : 0 < q)
    (real : Band b p q t f) (base : LowCap p q t f) (pos : Aligned p q t Y)
    (step : Up b p q X Y dual f g) : Band b p q t g := by
  obtain ⟨I,_,⟨H,⟨L,first⟩,_⟩,rfl⟩ := step
  obtain ⟨B,hB⟩ := finite_label hp hq H
  intro r
  obtain ⟨A,hA⟩ := pos.low r
  let T := -(B:Int)-A
  let M (x : Site) := Indexed p q I x ∧ T ≤ primary p q Y H x
  have quota (x : Site) (hx : M x) : SQuota (res b f) M x := by
    apply (first x hx.1).mono
    intro y _ e
    obtain ⟨iy,high,_⟩ := allowed_iff.mp e
    exact ⟨iy,Int.le_trans hx.2 high⟩
  have ok := good_raise real.local.good quota
  have cyl : Cyl (lattice p q t) (raise f M) := by
    intro x
    have eq : M (shift x (lattice p q t)) ↔ M x := by
      have m : repOf p q (shift x (lattice p q t)) = repOf p q x := rep_move p q t x
      simp only [M,Indexed,primary,m,projection_shift,pos.tangent,Int.add_zero]
    rw [raise,raise,real.cyl x]
    by_cases hx : M x
    · rw [flag_one hx,flag_one (eq.mpr hx)]
    · rw [flag_zero hx,flag_zero (mt eq.mp hx)]
  have low : LowCap p q t (raise f M) := by
    intro U
    obtain ⟨V,hV⟩ := base U
    exact ⟨V+1,fun x hx => Int.add_le_add (hV x hx) (flag_range M x).2⟩
  obtain ⟨cut,above⟩ := pos.high ((B:Int)-T)
  have same (x : Site) (hx : cut ≤ level p q t x) : raise f M x = f x := by
    have miss : ¬ M x := by
      rintro ⟨_,e⟩
      have := above x hx
      have := hB x
      unfold primary at e
      omega
    rw [raise,flag_zero miss,Int.add_zero]
  obtain ⟨u,hu,pu,fit⟩ := real.cut hp hq ok cyl low ⟨cut,same⟩ r
  refine ⟨u,hu,pu,?_⟩
  intro x hx
  rw [fit x hx,raise,raise]
  by_cases active : Indexed p q I x
  · have inc : M x := by
      refine ⟨active,?_⟩
      have := hA x (by omega)
      have := hB x
      unfold T primary
      omega
    rw [flag_one inc,flag_one active]
  · rw [flag_zero active,flag_zero (show ¬ M x from fun h => active h.1)]

end Arena.Point
