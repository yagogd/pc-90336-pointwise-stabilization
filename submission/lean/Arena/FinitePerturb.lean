import Arena.FiniteFace

/-! A partially valid template can be truncated uniformly even on rows
where validity was not required. Move its second member sufficiently close
to the primary member. This keeps the strict direction of perturbation
and leaves one whole unit of slack on the newly imposed lower bounds. -/

namespace Arena.Finite

open Slope

variable {b : Field} {f : Alt.Face} {v u : Site} {F G H : Signed}
  {l m : Template} {k d σ : Int} {x y : Site}

def pressure (f : Alt.Face) := toll (f.p + f.q) 0 + speedLimit f

def pad (f : Alt.Face) (l : Template) : Template :=
  fun x y => max (l x y) (-(pressure f : Int) - 1)

theorem pad_periodic (hl : TPeriodic f.p f.q l) : TPeriodic f.p f.q (pad f l) := by
  intro x y i e
  simp only [pad,hl _ _ i e]

theorem pad_validAt (h : ValidAt b l x) (f : Alt.Face) : ValidAt b (pad f l) x := by
  unfold ValidAt pad at *
  omega

theorem pad_bound (hk : 0 < k) (ha : Affine f.p f.q v F) (inter : Interior f v k)
    (defect : Scaled.Defect F k) (fit : Fits l k F) (e : Adj x y) :
    (pad f l x y).natAbs ≤ faceLimit f := by
  have high : l x y ≤ (pressure f : Int) :=
    Int.le_of_mul_le_mul_left (Int.le_trans (fit _ _ e)
      (Scaled.step_bound f.hp f.hq hk ha defect (inter.bound hk) e)) hk
  change (max (l x y) (-(pressure f : Int) - 1)).natAbs ≤ 3+3*pressure f
  omega

private theorem floor_edge (hk : 0 < k) (ha : Affine f.p f.q v F)
    (inter : Interior f v k) (defect : Scaled.Defect F k) (e : Adj x y) :
    k*(-(pressure f : Int)) ≤ F y - F x := by
  have h : F x - F y ≤ k*pressure f :=
    Scaled.step_bound f.hp f.hq hk ha defect (inter.bound hk) e.symm
  rw [Int.mul_neg]
  omega

theorem pad_fits (hk : 0 < k) (ha : Affine f.p f.q v F) (inter : Interior f v k)
    (defect : Scaled.Defect F k) (fit : Fits l k F) : Fits (pad f l) k F := by
  intro x y e
  have le := floor_edge hk ha inter defect e
  unfold pad
  by_cases h : -(pressure f : Int) - 1 ≤ l x y
  · rw [Int.max_eq_left h]; exact fit x y e
  · rw [Int.max_eq_right (by omega)]
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_left (by omega) (Int.le_of_lt hk)) le

private theorem slack {B C : Nat} {a b : Int} (hk : 0 < k) (hd : 0 < d)
    (h : k*(-(C : Int)) ≤ a) (g : -(B:Int) ≤ b) :
    (((B:Int)+1)*k+d)*(-(C:Int)-1) ≤ ((B:Int)+1)*a+b := by
  let M := (B:Int)+1
  have hm : 0 ≤ M := by unfold M; omega
  have mk : M ≤ M*k := by
    have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) hm
    rwa [Int.mul_one] at this
  have h1 := Int.mul_le_mul_of_nonneg_left h hm
  have h2 := Int.mul_nonneg (Int.le_of_lt hd) (Int.natCast_nonneg C)
  have e : (M*k+d)*(-(C:Int)-1) = M*(k*(-(C:Int)))-M*k-d*C-d := by grind
  change (M*k+d)*(-(C:Int)-1) ≤ M*a+b
  rw [e]
  have mm : M = (B:Int)+1 := rfl
  omega

theorem pad_member (hk : 0 < k) (ha : Affine f.p f.q v F) (inter : Interior f v k)
    (defect : Scaled.Defect F k) (fit : Fits l k F) (hd : 0 < d)
    (mem : Member f.p f.q l u d) (sgn : 0 < σ * (dot u f.t - d*f.m)) :
    ∃ w c, 0 < c ∧ Member f.p f.q (pad f l) w c ∧ 0 < σ * (dot w f.t - c*f.m) := by
  obtain ⟨H,ah,fh⟩ := mem
  obtain ⟨B,hB⟩ := ah.slope_bound f.hp f.hq
  let M := (B:Int)+1
  have hm : 0 ≤ M := by unfold M; omega
  have pos := Int.mul_nonneg hm (Int.le_of_lt hk)
  refine ⟨_,M*k+d,by omega,⟨_,(ha.scale M).add ah,?_⟩,?_⟩
  · intro x y e
    unfold pad
    by_cases h : -(pressure f : Int) - 1 ≤ l x y
    · rw [Int.max_eq_left h]
      exact ((fit.scale hm).add fh) x y e
    · rw [Int.max_eq_right (by omega)]
      have le := hB y x e.symm
      have := slack hk hd (floor_edge hk ha inter defect e)
        (show -(B:Int) ≤ H y - H x by omega)
      dsimp only [M]
      rw [Int.mul_sub ((B:Int)+1) (F y) (F x)] at this
      omega
  · rw [dot_symm,dot_shift,dot_symm _ u,dot_symm _ (times M v),dot_left,inter.1,
      Int.add_mul (M*k) d f.m,Int.mul_assoc M k f.m]
    have eq : M*(k*f.m) + dot u f.t - (M*(k*f.m) + d*f.m) = dot u f.t - d*f.m := by omega
    rwa [eq]

def fitsTest (p q : Nat) (l : Template) (k : Int) (F : Signed) : Bool :=
  (edges p q).all fun r => decide (k*l r.1 r.2 ≤ F r.2 - F r.1)

theorem fitsTest_iff {p q : Nat} (hp : 0 < p) (hq : 0 < q) (hl : TPeriodic p q l)
    (ha : Affine p q v F) (k : Int) : fitsTest p q l k F = true ↔ Fits l k F := by
  simp only [fitsTest,List.all_eq_true,decide_eq_true_eq]
  exact fits_edges hp hq hl ha k

def validBelow (b : Field) (p q : Nat) (l : Template) (G F : Signed) : Bool :=
  (residuesBox p q).all fun x => decide (G x < F x →
    (b x : Int) ≤ l x (E x) + l x (W x) + l x (N x) + l x (S x) + 3)

theorem validBelow_iff {p q : Nat} (hp : 0 < p) (hq : 0 < q)
    (per : Axial b p q) (hl : TPeriodic p q l) (ag : Affine p q v G) (af : Affine p q v F) :
    validBelow b p q l G F = true ↔ ∀ x, G x < F x → ValidAt b l x := by
  simp only [validBelow,List.all_eq_true,decide_eq_true_eq]
  refine on_sites hp hq (fun x => G x < F x → ValidAt b l x) ?_
  intro x i h
  rw [valid_shift per hl,ag,af]
  exact fun e => h (by omega)

def upTest (f : Alt.Face) (b : Field) (F : Signed) (k : Int) : Bool :=
  templateScan f.p f.q (faceLimit f) fun l =>
    lateralTest f b 1 l && fitsTest f.p f.q l k F

def downTest (f : Alt.Face) (b : Field) (G F : Signed) (k : Int) : Bool :=
  templateScan f.p f.q (faceLimit f) fun l =>
    validBelow b f.p f.q l G F && fitsTest f.p f.q l k F &&
      memberTest f.p f.q l (moveRows f (-1))

theorem upTest_iff (per : Axial b f.p f.q) (hk : 0 < k)
    (af : Affine f.p f.q v F) (inter : Interior f v k) :
    upTest f b F k = true ↔ f.Perturb b F k (fun _ => True) 1 := by
  unfold upTest
  constructor
  · intro h
    obtain ⟨l,hl,e⟩ := templateScan_sound h
    rw [Bool.and_eq_true,lateralTest_iff per hl,fitsTest_iff f.hp f.hq hl af] at e
    exact e.1.perturb hl e.2
  · intro h
    refine perturb_scan hk af inter h ?_
    intro l hl st fit
    rw [Bool.and_eq_true,lateralTest_iff per hl,fitsTest_iff f.hp f.hq hl af]
    exact ⟨st,fit⟩

theorem downTest_iff (per : Axial b f.p f.q) (hk : 0 < k)
    (af : Affine f.p f.q v F) (ag : Affine f.p f.q v G) (inter : Interior f v k)
    (defect : Scaled.Defect F k) :
    downTest f b G F k = true ↔ f.Perturb b F k (fun x => G x < F x) (-1) := by
  unfold downTest
  constructor
  · intro h
    obtain ⟨l,hl,e⟩ := templateScan_sound h
    simp only [Bool.and_eq_true,validBelow_iff f.hp f.hq per hl ag af,
      fitsTest_iff f.hp f.hq hl af,memberTest_iff f.hp f.hq hl (moveRows_spec f (-1))] at e
    obtain ⟨⟨valid,fit⟩,d,v,_,hd,sgn,mem⟩ := e
    exact ⟨l,v,d,hl,valid,fit,hd,mem,sgn⟩
  · rintro ⟨l,u,d,hl,valid,fit,hd,mem,sgn⟩
    obtain ⟨w,c,hc,mw,mov⟩ := pad_member hk af inter defect fit hd mem sgn
    refine templateScan_hits f.hp f.hq (pad_periodic hl) ?_
    intro m hm agree
    have same : SameEdges (pad f l) m :=
      fun x y e => agree _ _ e (pad_bound hk af inter defect fit e)
    simp only [Bool.and_eq_true,validBelow_iff f.hp f.hq per hm ag af,
      fitsTest_iff f.hp f.hq hm af,memberTest_iff f.hp f.hq hm (moveRows_spec f (-1))]
    refine ⟨⟨?_,same.fits (pad_fits hk af inter defect fit)⟩,c,w,0,hc,mov,same.member mw⟩
    intro x h
    unfold ValidAt
    rw [same _ _ (.inl rfl),same _ _ (.inr (.inl rfl)),same _ _ (.inr (.inr (.inl rfl))),
      same _ _ (.inr (.inr (.inr rfl)))]
    exact pad_validAt (valid x h) f

end Arena.Finite
