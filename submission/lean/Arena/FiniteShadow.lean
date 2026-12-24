import Arena.FinitePerturb
import Arena.AltBandSearch
import Arena.AltCeil

/-! The shadow uses two affine fields at the given denominator. Their
contact fixes a common additive normalization. The band test gives one
slope bound and the primary perturbation gives the other. -/

namespace Arena.Finite

open Slope

variable {b : Field} {f : Alt.Face} {v x : Site} {F G : Signed}
  {k e : Int} {p q D B : Nat}

def shadowBound (f : Alt.Face) (D : Nat) (k : Int) : Nat :=
  k.toNat + (k.toNat * pressure f + k.toNat * (D+1)) * (2*(f.p+f.q))

theorem perturb_defect (hk : 0 < k) (h : f.Perturb b F k (fun _ => True) 1) :
    Scaled.Defect F k := by
  obtain ⟨l,_,_,_,valid,fit,_⟩ := h
  exact Scaled.defect fit (b := b) (fun x => valid x trivial) hk

theorem primary_slope (hk : 0 < k) (ha : Affine f.p f.q v F) (inter : Interior f v k)
    (defect : Scaled.Defect F k) : SlopeBound F (k.toNat * pressure f) := by
  intro x y e
  have high : F y - F x ≤ k*pressure f :=
    Scaled.step_bound f.hp f.hq hk ha defect (inter.bound hk) e
  rw [Int.natCast_mul,Int.toNat_of_nonneg (Int.le_of_lt hk)]
  omega

theorem shadow_slope (hk : 0 < k)
    (band : f.BandD b D (fun x => Alt.Face.ceil k (G x))) :
    SlopeBound G (k.toNat * (D+1)) := by
  intro x y e
  obtain ⟨h,_,_,sl,eq⟩ := band ((f.Y x).natAbs + (f.Y y).natAbs)
  have step := sl x y e
  rw [eq x (by omega),eq y (by omega)] at step
  change Alt.Face.ceil k (G y) ≤ Alt.Face.ceil k (G x) + D at step
  have low : ¬ k*((D:Int)+1) ≤ G y - G x := by
    intro ge
    have := Alt.Face.ceil_step hk ge
    omega
  rw [Int.natCast_mul,Int.toNat_of_nonneg (Int.le_of_lt hk),Int.natCast_add,Int.natCast_one]
  omega

theorem contact_rep (af : Affine p q v F) (ag : Affine p q v G)
    (hp : 0 < p) (hq : 0 < q) (e : G x = F x) :
    G (repOf p q x) = F (repOf p q x) := by
  have := af.expand hp hq x
  have := ag.expand hp hq x
  omega

private theorem centered {z y : Site} {r : Nat} {t : Int}
    (sl : SlopeBound F B) (hz : radius z ≤ r) (hy : radius y ≤ r)
    (near : (F z + k*t).natAbs ≤ k.toNat) :
    (F y + k*t).natAbs ≤ k.toNat + B*(2*r) := by
  have a : radius (vec z y) ≤ 2*r := by
    unfold radius at hz hy
    simp only [vec,radius]
    omega
  have b : radius (vec y z) ≤ 2*r := by
    unfold radius at hz hy
    simp only [vec,radius]
    omega
  have := Nat.mul_le_mul_left B a
  have := Nat.mul_le_mul_left B b
  have := sl.close z y
  have := sl.close y z
  omega

theorem normalize_shadow (hk : 0 < k) (af : Affine f.p f.q v F)
    (ag : Affine f.p f.q v G) (inter : Interior f v k)
    (up : f.Perturb b F k (fun _ => True) 1) (hit : ∃ x, G x = F x)
    (band : f.BandD b D (fun x => Alt.Face.ceil k (G x))) :
    ∃ t : Int, ∀ x, radius x ≤ f.p + f.q →
      (F x + k*t).natAbs ≤ shadowBound f D k ∧ (G x + k*t).natAbs ≤ shadowBound f D k := by
  obtain ⟨w,hw⟩ := hit
  let z := repOf f.p f.q w
  have eq : G z = F z := contact_rep af ag f.hp f.hq hw
  have rz : radius z ≤ f.p+f.q := rep_radius f.hp f.hq w
  let t := -(G z / k)
  have ng : (G z + k*t).natAbs ≤ k.toNat := by
    have := Int.emod_add_mul_ediv (G z) k
    have := Int.emod_nonneg (G z) (Int.ne_of_gt hk)
    have := Int.emod_lt_of_pos (G z) hk
    unfold t
    rw [Int.mul_neg]
    omega
  have nf : (F z + k*t).natAbs ≤ k.toNat := by rwa [← eq]
  have sf := primary_slope hk af inter (perturb_defect hk up)
  have sg := shadow_slope hk band
  refine ⟨t,fun x hx => ?_⟩
  have := centered sf rz hx nf
  have := centered sg rz hx ng
  unfold shadowBound
  rw [Nat.add_mul]
  omega

theorem band_plus (hk : 0 < k) (band : f.BandD b D (fun x => Alt.Face.ceil k (G x))) (t : Int) :
    f.BandD b D (fun x => Alt.Face.ceil k (G x + k*t)) := by
  intro r
  obtain ⟨u,hu,cu,sl,eq⟩ := band r
  refine ⟨_,hu.plus t,cu.plus t,?_,?_⟩
  · intro x y e
    have := sl x y e
    dsimp only
    omega
  · intro x hx
    change u x + t = Alt.Face.ceil k (G x + k*t)
    rw [Alt.Face.ceil_shift hk]
    exact congrArg (· + t) (eq x hx)

theorem perturb_plus {Q R : Site → Prop} {σ : Int} (pt : f.Perturb b F k Q σ)
    (t : Int) (imp : ∀ x, R x → Q x) : f.Perturb b (fun x => F x+t) k R σ := by
  obtain ⟨l,u,d,hl,valid,fit,rest⟩ := pt
  exact ⟨l,u,d,hl,fun x h => valid x (imp x h),fit.plus t,rest⟩

def namedScan (p q B : Nat) (v : Site) (test : Signed → Bool) : Bool :=
  signedAny p q B fun a => test (phase p q v a)

theorem namedScan_sound (hp : 0 < p) (hq : 0 < q) {test : Signed → Bool}
    (h : namedScan p q B v test = true) : ∃ F, Affine p q v F ∧ test F = true := by
  obtain ⟨a,_,yes⟩ := List.any_eq_true.mp h
  exact ⟨_,affine_phase hp hq v _,yes⟩

theorem namedScan_hits (hp : 0 < p) (hq : 0 < q) (af : Affine p q v F)
    (bound : ∀ x, radius x ≤ p+q → (F x).natAbs ≤ B)
    {test : Signed → Bool} (h : test F = true) : namedScan p q B v test = true := by
  unfold namedScan
  refine signedAny_hits F ?_
  intro a same
  have eq : phase p q v a = F := by
    funext x
    unfold phase
    rw [same _ (repOf_mem hp hq x) (bound _ (rep_radius hp hq _))]
    exact (af.expand hp hq x).symm
  rwa [eq]

def contactTest (p q : Nat) (G F : Signed) : Bool :=
  (residuesBox p q).all (fun x => decide (G x ≤ F x)) &&
    (residuesBox p q).any (fun x => decide (G x = F x))

theorem contactTest_iff (hp : 0 < p) (hq : 0 < q) (af : Affine p q v F) (ag : Affine p q v G) :
    contactTest p q G F = true ↔ (∀ x, G x ≤ F x) ∧ ∃ x, G x = F x := by
  simp only [contactTest,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨le,x,_,eq⟩
    refine ⟨?_,x,eq⟩
    intro y
    have := le _ (repOf_mem hp hq y)
    rw [af.expand hp hq y,ag.expand hp hq y]
    omega
  · rintro ⟨le,x,eq⟩
    exact ⟨fun x _ => le x,_,repOf_mem hp hq x,contact_rep af ag hp hq eq⟩

def endpointTest (f : Alt.Face) (b : Field) (D : Nat) (k e : Int) : Bool :=
  let v := times e f.indexY
  let B := shadowBound f D k
  decide (f.m = 0 ∧ k*f.lo < e ∧ e < k*f.hi) &&
    namedScan f.p f.q B v fun F => upTest f b F k &&
      namedScan f.p f.q B v fun G =>
        contactTest f.p f.q G F && f.testBand b D k e G && downTest f b G F k

theorem endpoint_speed (f : Alt.Face) (e : Int) :
    dot (times e f.indexY) f.t = 0 ∧ dot (times e f.indexY) f.s = e := by
  rw [dot_left,dot_left,f.indexY_t,f.indexY_s,Int.mul_zero,Int.mul_one]
  exact ⟨rfl,rfl⟩

theorem endpointTest_sound (per : Axial b f.p f.q) (c : f.Rates b D)
    (ep : e = c.left ∨ e = c.right)
    (h : endpointTest f b D c.den e = true) : f.Violation c := by
  have hk := c.den_pos
  simp only [endpointTest,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hm,lo,hi⟩,test⟩ := h
  let v := times e f.indexY
  obtain ⟨ht,hs⟩ := endpoint_speed f e
  have inter : Interior f v c.den := by
    unfold Interior v
    rw [ht,hs,hm,Int.mul_zero]
    exact ⟨rfl,lo,hi⟩
  obtain ⟨F,af,first⟩ := namedScan_sound f.hp f.hq test
  rw [Bool.and_eq_true,upTest_iff per hk af inter] at first
  obtain ⟨up,sub⟩ := first
  obtain ⟨G,ag,second⟩ := namedScan_sound f.hp f.hq sub
  rw [Bool.and_eq_true,Bool.and_eq_true,contactTest_iff f.hp f.hq af ag,
    downTest_iff per hk af ag inter (perturb_defect hk up)] at second
  obtain ⟨⟨⟨le,hit⟩,band⟩,neg⟩ := second
  exact ⟨v,F,c.den,hk,af,inter.1,inter.2.1,inter.2.2,up,.inr (.inr
    ⟨hm,rfl,by rw [hs]; exact ep,G,ag,le,hit,Alt.Face.testBand_sound per hk ag band,neg⟩)⟩

theorem endpointTest_complete (per : Axial b f.p f.q) (hk : 0 < k)
    (af : Affine f.p f.q v F) (inter : Interior f v k)
    (up : f.Perturb b F k (fun _ => True) 1)
    (hm : f.m = 0) (ag : Affine f.p f.q v G)
    (le : ∀ x, G x ≤ F x) (hit : ∃ x, G x = F x)
    (band : f.BandD b D (fun x => Alt.Face.ceil k (G x)))
    (down : f.Perturb b F k (fun x => G x < F x) (-1)) :
    endpointTest f b D k (dot v f.s) = true := by
  have speed : times (dot v f.s) f.indexY = v := by
    have e := velocity_decomp f v
    rw [inter.1,hm,Int.mul_zero,times_zero,O_shift] at e
    exact e.symm
  obtain ⟨t,bound⟩ := normalize_shadow hk af ag inter up hit band
  let F' : Signed := fun x => F x+k*t
  let G' : Signed := fun x => G x+k*t
  have af' : Affine f.p f.q v F' := af.plus _
  have ag' : Affine f.p f.q v G' := ag.plus _
  have up' : f.Perturb b F' k (fun _ => True) 1 := perturb_plus up (k*t) (fun _ h => h)
  have down' : f.Perturb b F' k (fun x => G' x < F' x) (-1) :=
    perturb_plus down (k*t) (fun x h => by dsimp only [F',G'] at h; omega)
  simp only [endpointTest,speed,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨hm,inter.2⟩,namedScan_hits f.hp f.hq af' (fun x hx => (bound x hx).1) ?_⟩
  rw [Bool.and_eq_true,upTest_iff per hk af' inter]
  refine ⟨up',namedScan_hits f.hp f.hq ag' (fun x hx => (bound x hx).2) ?_⟩
  rw [Bool.and_eq_true,Bool.and_eq_true,contactTest_iff f.hp f.hq af' ag',
    downTest_iff per hk af' ag' inter (perturb_defect hk up')]
  obtain ⟨x,hx⟩ := hit
  exact ⟨⟨⟨fun y => Int.add_le_add_right (le y) _,x,congrArg (· + k*t) hx⟩,
    Alt.Face.testBand_complete per hk (band_plus hk band t) _⟩,down'⟩

def violationTest (f : Alt.Face) (b : Field) (D : Nat) (den left right : Int) : Bool :=
  regularTest f b den left right || endpointTest f b D den left || endpointTest f b D den right

theorem violationTest_sound (per : Axial b f.p f.q) (c : f.Rates b D)
    (h : violationTest f b D c.den c.left c.right = true) : f.Violation c := by
  rw [violationTest,Bool.or_eq_true,Bool.or_eq_true,regularTest_iff per c] at h
  rcases h with (⟨v,F,k,hk,ha,inter,up,down⟩|left)|right
  · exact ⟨v,F,k,hk,ha,inter.1,inter.2.1,inter.2.2,up,down.imp_right Or.inl⟩
  · exact endpointTest_sound per c (.inl rfl) left
  · exact endpointTest_sound per c (.inr rfl) right

theorem violationTest_complete (per : Axial b f.p f.q) (c : f.Rates b D)
    (h : f.ViolationD c) : violationTest f b D c.den c.left c.right = true := by
  rw [violationTest,Bool.or_eq_true,Bool.or_eq_true,regularTest_iff per c]
  obtain ⟨v,F,k,hk,ha,ht,lo,hi,up,down⟩ := h
  have inter : Interior f v k := ⟨ht,lo,hi⟩
  rcases down with sp|neg|⟨hm,rfl,ep,G,ag,le,hit,band,neg⟩
  · exact .inl (.inl ⟨v,F,k,hk,ha,inter,up,.inl sp⟩)
  · exact .inl (.inl ⟨v,F,k,hk,ha,inter,up,.inr neg⟩)
  · have yes := endpointTest_complete per hk ha inter up hm ag le hit band neg
    rcases ep with h|h
    · rw [h] at yes; exact .inl (.inr yes)
    · rw [h] at yes; exact .inr yes

end Arena.Finite
