import Arena.TiltError
import Arena.TiltTrace

/-! Propagation along a common template and filling intermediate bands.
All band quantifiers in this file are finite-window quantifiers. -/
namespace Arena.Slope

variable {b : Field} {f g h w : Signed} {p q : Nat} {t v s x y : Site}
  {l : Template} {n m k d : Int}

theorem Cyl.floor (hf : Cyl t f) (k : Int) : Cyl t (fun x => f x / k) := by
  intro x; dsimp only; rw [hf]

theorem Cyl.min (hf : Cyl t f) (hg : Cyl t g) : Cyl t (fun x => min (f x) (g x)) := by
  intro x; dsimp only; rw [hf,hg]

theorem Cyl.max (hf : Cyl t f) (hg : Cyl t g) : Cyl t (fun x => max (f x) (g x)) := by
  intro x; dsimp only; rw [hf,hg]

theorem Affine.normal_cyl (hf : Affine p q (times n (normal t)) f) :
    Cyl (lattice p q t) f := hf.cyl (by rw [dot_left,normal_orthogonal,Int.mul_zero])

/-- An increasing step from a nonnegative attainable rate, with agreement
of the templates. There is no uniform bound required on the graph of h. -/
theorem Band.propagate (hb : Band b p q t f) (hp : 0 < p) (hq : 0 < q)
    (lf : Fits l 1 f) (lg : Fits l 1 g) (vl : Valid b l) (cg : Cyl (lattice p q t) g)
    (rf : Rate p q t f n k) (rg : Rate p q t g m d)
    (hk : 0 < k) (hd : 0 < d) (hm : 0 ≤ m) (gap : n*d < m*k) : Band b p q t g := by
  intro r
  obtain ⟨B,hB⟩ := rf.bounded hk r
  obtain ⟨C,hC⟩ := rg.bounded hd r
  let A := (B:Int)+C
  let F : Signed := fun x => f x + A
  let H : Signed := fun x => min (g x) (F x)
  obtain ⟨a,ha,_⟩ := (rf.plus A).separate rg hk hd gap
  have high : ∀ x, a ≤ level p q t x → H x = F x := by
    intro x hx; exact Int.min_eq_right (ha x hx)
  have mid : ∀ x, (level p q t x).natAbs ≤ r → H x = g x := by
    intro x hx; have := hB x hx; have := hC x hx
    dsimp only [H,F,A]; omega
  have upper (u : Int) : ∃ v : Int, ∀ x, level p q t x ≤ u → H x ≤ v := by
    obtain ⟨v,hv⟩ := rg.below hd hm u
    exact ⟨v,fun x hx => Int.le_trans (Int.min_le_left ..) (hv x hx)⟩
  have Hband : Band b p q t H := (hb.plus A).cut hp hq ((lg.min (lf.plus A)).good vl)
    (cg.min (hb.cyl.plus A)) upper ⟨a,high⟩
  obtain ⟨w,hw,wc,eq⟩ := Hband r
  exact ⟨w,hw,wc,fun x hx => (eq x hx).trans (mid x hx)⟩

theorem Band.propagate_floor (hb : Band b p q t (fun x => f x / k))
    (hp : 0 < p) (hq : 0 < q)
    (af : Affine p q (times n (normal t)) f) (ag : Affine p q (times m (normal t)) g)
    (lf : Fits l k f) (lg : Fits l d g) (vl : Valid b l)
    (hk : 0 < k) (hd : 0 < d) (hm : 0 ≤ m) (gap : n*d < m*k) :
    Band b p q t (fun x => g x / d) :=
  hb.propagate hp hq (lf.floor hk) (lg.floor hd) vl (ag.normal_cyl.floor _)
    ((af.rate hp hq).floor hk) ((ag.rate hp hq).floor hd) hk hd hm gap

/-- Two-sided replacement. Here w need not be periodic in the axial
direction. A new periodic witness is possible if w itself is periodic. -/
theorem Band.engulf_window (hb : Band b p q t f) (hp : 0 < p) (hq : 0 < q)
    (gw : Good b w)
    (upper : ∀ r : Nat, ∃ B : Int, ∀ x, (level p q t x).natAbs ≤ r → w x ≤ B)
    (inside : ∀ r : Nat, ∃ A : Int, ∀ x, (level p q t x).natAbs ≤ r → f x - w x ≤ A)
    (outside : ∀ A : Int, ∃ L : Nat, ∀ x, L ≤ (level p q t x).natAbs → w x+A ≤ f x)
    (r : Nat) :
    ∃ h, Physical b h ∧ (Cyl (lattice p q t) w → Cyl (lattice p q t) h) ∧
      ∀ x, (level p q t x).natAbs ≤ r → h x = w x := by
  obtain ⟨A,hA⟩ := inside r
  obtain ⟨L,hL⟩ := outside A
  obtain ⟨J,hJ⟩ := (level_affine hp hq t).slope_bound hp hq
  obtain ⟨B,hB⟩ := upper (r+L)
  obtain ⟨g,hg,cg,eq⟩ := hb (r+L+J)
  obtain ⟨C,hC⟩ := hg.2
  let U := fun x => (level p q t x).natAbs ≤ r+L
  let h := fun x => if U x then max (g x + -A) (w x) else g x + -A
  have border (x y : Site) (hx : U x) (e : Adj x y) (hy : ¬ U y) : w y ≤ g y + -A := by
    have := hJ x y e
    have := hJ y x e.symm
    unfold U at hx hy
    rw [eq y (by omega)]
    have := hL y (by omega); omega
  refine ⟨h,⟨(hg.1.plus (-A)).splice gw border,max (C-A) B,?_⟩,?_,?_⟩
  · intro x
    have := hC x
    dsimp only [h,U]; split
    · have := hB x (by assumption); omega
    · omega
  · intro cw x
    dsimp only [h,U]; rw [level_cyl hp hq t x,cg x,cw x]
  · intro x hx
    dsimp only [h,U]; rw [eq x (by omega)]
    have := hA x hx; split <;> omega

/-- A form of the preceding lemma for functions which may have no
lower bound on fixed strips (notably a minimum with a transverse plane).
Only exact agreement in a ball is needed. -/
theorem Band.engulf_local (hb : Band b p q t f) (hp : 0 < p) (hq : 0 < q)
    (gw : Good b w)
    (upper : ∀ r : Nat, ∃ B : Int, ∀ x, (level p q t x).natAbs ≤ r → w x ≤ B)
    (outside : ∀ A : Int, ∃ L : Nat, ∀ x, L ≤ (level p q t x).natAbs → w x+A ≤ f x) :
    Local b w := by
  intro r
  obtain ⟨R,hR⟩ := level_ball p q t r
  obtain ⟨A,hA⟩ := finite_signed_bound (fun x => f x - w x) r
  obtain ⟨L,hL⟩ := outside A
  obtain ⟨J,hJ⟩ := (level_affine hp hq t).slope_bound hp hq
  obtain ⟨B,hB⟩ := upper (R+L)
  obtain ⟨g,hg,_,eq⟩ := hb (R+L+J)
  obtain ⟨C,hC⟩ := hg.2
  let U := fun x => (level p q t x).natAbs ≤ R+L
  let h := fun x => if U x then max (g x + -(A:Int)) (w x) else g x + -(A:Int)
  have border (x y : Site) (hx : U x) (e : Adj x y) (hy : ¬ U y) :
      w y ≤ g y + -(A:Int) := by
    have := hJ x y e
    have := hJ y x e.symm
    unfold U at hx hy
    rw [eq y (by omega)]
    have := hL y (by omega); omega
  refine ⟨h,⟨(hg.1.plus (-(A:Int))).splice gw border,max (C-A) B,?_⟩,?_⟩
  · intro x
    have := hC x
    dsimp only [h,U]; split
    · have := hB x (by assumption); omega
    · omega
  · intro x hx
    have := hR x hx
    have ax := hA x (by unfold Box; unfold radius at hx; omega)
    dsimp only [h,U]; rw [eq x (by omega)]; split <;> omega

end Arena.Slope
