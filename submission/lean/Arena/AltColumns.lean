import Arena.AltSmooth

/-! Maxima along positive rays and the trace at infinity. A high barrier
forces every maximiser in a prescribed window away from the origin. -/
namespace Arena.Alt.Face
open Arena.Slope

variable (f : Face)

def spread (D : Nat) := D * (f.p + f.q)
def reach (w W : Nat) := f.p + f.q + w * radius f.T + W * radius f.S'

theorem pt_base (x : Site) : f.pt x 0 0 = repOf f.p f.q x := by
  simp [pt,idx,times_zero,shift_O,move_zero]

theorem pt_shift (x : Site) (z y : Int) :
    f.pt x z y = shift (shift (repOf f.p f.q x) (times z f.T)) (times y f.S') := by
  have a := f.point_step x z 0 y
  have b := f.point_slide x 0 0 z
  rw [Int.zero_add] at a b
  rw [a,b,f.pt_base]

theorem radius_times (x : Site) (z : Int) :
    radius (times z x) = z.natAbs * radius x := by
  simp only [radius,times,Int.natAbs_mul,Nat.mul_add]

theorem pt_radius {w W : Nat} {z y : Int} (x : Site)
    (hz : z.natAbs ≤ w) (hy : y.natAbs ≤ W) : radius (f.pt x z y) ≤ f.reach w W := by
  rw [f.pt_shift]
  apply Nat.le_trans (radius_add _ _)
  apply Nat.add_le_add (Nat.le_trans (radius_add _ _) _) _
  · rw [radius_times]
    exact Nat.add_le_add (rep_radius f.hp f.hq _) (Nat.mul_le_mul_right _ hz)
  · rw [radius_times]; exact Nat.mul_le_mul_right _ hy

theorem cyl_read {G : Signed} (cyl : Cyl f.T G) (x : Site) (z y : Int) :
    G (f.pt x z y) = G (f.pt x 0 y) := by
  have a := f.point_slide x 0 y z
  rw [Int.zero_add] at a
  rw [a,cyl.multiple]

theorem cyl_decomp {G : Signed} (cyl : Cyl f.T G) (x : Site) :
    G x = G (f.pt x 0 (f.Y x)) :=
  (congrArg G (f.point_decomp x)).symm.trans (f.cyl_read cyl x _ _)

private theorem pair_close {D : Nat} {h : Signed} (hd : SlopeBound h D)
    {r : Nat} {x y : Site} (e : radius (vec x y) ≤ r) :
    h y ≤ h x + ↑(D*r) ∧ h x ≤ h y + ↑(D*r) := by
  have eq : radius (vec y x) = radius (vec x y) := by simp only [radius,vec]; omega
  have := Nat.mul_le_mul_left D e
  have hx := hd.close x y
  have hy := hd.close y x
  rw [eq] at hy
  omega

theorem pt_close {D : Nat} {h : Signed} (hd : SlopeBound h D) (x : Site) (z y : Int) :
    h (f.pt x z y) ≤ h (f.pt O z y) + ↑(f.spread D) ∧
    h (f.pt O z y) ≤ h (f.pt x z y) + ↑(f.spread D) :=
  pair_close hd (by rw [f.rep_sub]; exact rep_radius f.hp f.hq _)

theorem ray_close {D W : Nat} {h : Signed} (hd : SlopeBound h D)
    (x : Site) (z y : Int) (hy : y.natAbs ≤ W) :
    h (times z f.T) ≤ h (f.pt x z y) + ↑(D*f.reach 0 W) := by
  apply (pair_close hd (x:=times z f.T) (y:=f.pt x z y) _).2
  have e : vec (times z f.T) (f.pt x z y) = f.pt x 0 y := by
    rw [pt_shift,pt_shift,times_zero,shift_O]
    apply Prod.ext <;> simp only [vec,shift] <;> omega
  rw [e]
  exact f.pt_radius x (by decide) hy

/-- The selected heights need not be unique. At the far end of a
column, an equality can only survive at cost zero, and must then belong
to the upper trace. -/
structure Columns (b : Field) (D W w : Nat) where
  h : Signed
  G : Signed
  U : Site → Int → Int
  phys : Physical b h
  slope : SlopeBound h D
  gphys : Physical b G
  trace : Trace h f.T G
  attain : ∀ x y, ∃ z, 0 ≤ z ∧ h (f.pt x z y) - f.m*z = U x y
  dom : ∀ x z y, 0 ≤ z → h (f.pt x z y) - f.m*z ≤ U x y
  edge : ∃ T : Int, ∀ x, 0 ≤ f.Z x → (f.Y x).natAbs ≤ W →
    h x - f.m*f.Z x = U x (f.Y x) →
    ↑w ≤ f.Z x ∧ (f.Z x ≤ T ∨ (f.m = 0 ∧ h x ≤ G x))

variable {f} {b : Field} {D W w : Nat}

theorem column_support {C κ : Nat} (per : Axial b f.p f.q) (drop : f.Falls b D C κ)
    (H R w : Nat) :
    ∃ (W : Nat) (A : f.Columns b D W w) (N c o : Int),
      o.natAbs + H ≤ W ∧ f.Support (A.U O) H R κ N c o := by
  obtain ⟨W,N,supp⟩ := f.finite_support H R C drop.1
  let L := D*f.reach w W
  let K := D*f.reach 0 W
  obtain ⟨h,M,phys,sl,⟨low,hlo⟩,atO,hM,⟨j,hj,hjM⟩,bound⟩ :=
    drop.2 W ((L:Int)+K+1)
  obtain ⟨top,ht⟩ := phys.2
  obtain ⟨G,tr⟩ := trace_exists hlo ht f.T
  have gp := tr.physical (show Period b f.T from per.period f.t.1 f.t.2) phys
  let value (x : Site) (y z : Int) := h (f.pt x z y) - f.m*z
  have pick (i : Site × Int) := intMax (fun z : Int => 0 ≤ z) (value i.1 i.2)
    0 (by decide) top (fun z hz => by
      have := ht (f.pt i.1 z i.2)
      have := Int.mul_nonneg f.nonneg hz
      unfold value; omega)
  obtain ⟨z,hz⟩ := Classical.axiomOfChoice pick
  let U (x : Site) (y : Int) := value x y (z (x,y))
  have attain (x : Site) (y : Int) : ∃ u, 0 ≤ u ∧ h (f.pt x u y) - f.m*u = U x y :=
    ⟨z (x,y),(hz (x,y)).1,rfl⟩
  have dom (x : Site) (u y : Int) (hu : 0 ≤ u) :
      h (f.pt x u y) - f.m*u ≤ U x y := (hz (x,y)).2 u hu
  have hi (x : Site) (y : Int) (hy : y.natAbs ≤ W) : (L:Int) < U x y := by
    have := dom x j y hj
    have := f.ray_close sl x j y hy
    unfold K at hM; omega
  have cut : ∃ T : Int, ∀ x, 0 ≤ f.Z x → (f.Y x).natAbs ≤ W →
      h x - f.m*f.Z x = U x (f.Y x) →
      ↑w ≤ f.Z x ∧ (f.Z x ≤ T ∨ (f.m = 0 ∧ h x ≤ G x)) := by
    obtain ⟨n,stop⟩ := tr.on_ball (f.reach 0 W)
    refine ⟨max (n:Int) top,?_⟩
    intro x hZ hY eq
    have high := hi x (f.Y x) hY
    constructor
    · apply Classical.byContradiction; intro small
      have hr : radius x ≤ f.reach w W := by
        have := f.pt_radius (w:=w) x (z:=f.Z x) (by omega) hY
        rwa [point_decomp] at this
      have := Nat.mul_le_mul_left D hr
      have := Int.mul_nonneg f.nonneg hZ
      have := sl.origin x
      unfold L at high; omega
    by_cases hsmall : f.Z x ≤ max (n:Int) top
    · exact Or.inl hsmall
    right
    have hm : f.m = 0 := by
      have := f.nonneg
      apply Classical.byContradiction; intro hpos
      have h := Int.mul_le_mul_of_nonneg_right (show 1 ≤ f.m by omega) hZ
      rw [Int.one_mul] at h
      have := ht x
      omega
    refine ⟨hm,?_⟩
    have hit := stop (f.Z x).toNat (by omega) (f.pt x 0 (f.Y x))
      (f.pt_radius x (by decide) hY)
    have e := f.point_slide x 0 (f.Y x) (f.Z x)
    rw [Int.zero_add,point_decomp] at e
    rw [Int.toNat_of_nonneg hZ,← e,←f.cyl_decomp tr.period] at hit
    exact hit
  have zero : M ≤ U O 0 := by
    have := dom O j 0 hj
    rw [point_zero,hjM] at this
    exact this
  have upper (y : Int) (hy : y.natAbs ≤ W) : (κ:Int)*(U O y-M) ≤
      (κ:Int)*(max (f.lo*y) (f.hi*y)+C) - ↑y.natAbs := by
    obtain ⟨k,hk,hk'⟩ := attain O y
    have := bound (f.pt O k y) (by rw [Z_pt]; exact hk) (by rwa [Y_pt])
    rwa [Y_pt,Z_pt,hk'] at this
  obtain ⟨c,o,near,_,hs⟩ := supp (U O) M zero upper
  exact ⟨W,⟨h,G,U,phys,sl,gp,tr,attain,dom,cut⟩,N,c,o,near,hs⟩

end Arena.Alt.Face
