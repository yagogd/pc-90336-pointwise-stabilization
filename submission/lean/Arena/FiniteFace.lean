import Arena.FinitePass
import Arena.AltBands

/-! Effective tests for the open part of a face. In particular, these
systems share the primary velocity and profile across both directions,
while their perturbations have independent rational velocities. -/

namespace Arena.Finite

open Slope

variable {b : Field} {f : Alt.Face} {v : Site} {F : Signed} {k d σ : Int}
  {l m : Template} {D : Nat}

def Interior (f : Alt.Face) (v : Site) (k : Int) : Prop :=
  dot v f.t = k*f.m ∧ k*f.lo < dot v f.s ∧ dot v f.s < k*f.hi

def speedLimit (f : Alt.Face) : Nat :=
  f.m.natAbs * radius f.indexZ + (f.lo.natAbs + f.hi.natAbs) * radius f.indexY

theorem velocity_decomp (f : Alt.Face) (v : Site) :
    v = shift (times (dot v f.t) f.indexZ) (times (dot v f.s) f.indexY) := by
  apply Prod.ext
  · have := congrArg (· * v.1) f.orientation
    simp only [shift,times,dot,Alt.Face.indexZ,Alt.Face.indexY,turn,determinant] at *
    grind
  · have := congrArg (· * v.2) f.orientation
    simp only [shift,times,dot,Alt.Face.indexZ,Alt.Face.indexY,turn,determinant] at *
    grind

theorem Interior.bound (h : Interior f v k) (hk : 0 < k) :
    (radius v : Int) ≤ k*speedLimit f := by
  obtain ⟨eq,lo,hi⟩ := h
  have b : (dot v f.s).natAbs ≤ k.natAbs*(f.lo.natAbs + f.hi.natAbs) := by
    rw [Nat.mul_add,← Int.natAbs_mul,← Int.natAbs_mul]
    omega
  have le : radius v ≤ k.natAbs * speedLimit f := by
    rw [velocity_decomp f v]
    refine Nat.le_trans (radius_add _ _) ?_
    rw [Slope.radius_times,Slope.radius_times,eq,Int.natAbs_mul,speedLimit,Nat.mul_add,
      ← Nat.mul_assoc k.natAbs,← Nat.mul_assoc k.natAbs]
    exact Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_right _ b)
  have := Int.ofNat_le.mpr le
  rwa [Int.natCast_mul,show (k.natAbs : Int) = k by omega] at this

def faceRows (f : Alt.Face) : Linear.System :=
  Linear.eq (dotForm f.t) (Linear.const f.m) ++
    [Linear.lt (Linear.const f.lo) (dotForm f.s),
     Linear.lt (dotForm f.s) (Linear.const f.hi)]

theorem faceRows_spec (f : Alt.Face) :
    Encodes (faceRows f) (fun d v _ => Interior f v d) := by
  intro d u
  rw [faceRows,Linear.holds_append,Linear.holds_eq]
  simp [Interior,Int.mul_comm d]

def moveRows (f : Alt.Face) (σ : Int) : Linear.System :=
  [Linear.lt (Linear.const 0) (Linear.scale σ
    (Linear.sub (dotForm f.t) (Linear.const f.m)))]

theorem moveRows_spec (f : Alt.Face) (σ : Int) :
    Encodes (moveRows f σ) (fun d v _ => 0 < σ * (dot v f.t - d*f.m)) := by
  intro d u
  simp [moveRows,Int.mul_comm d]

def zeroRows (s : Site) : Linear.System :=
  Linear.eq (dotForm s) (Linear.const 0)

def gapRows (s : Site) (den left right : Int) : Linear.System :=
  [Linear.lt (Linear.const left) (Linear.scale den (dotForm s)),
   Linear.lt (Linear.scale den (dotForm s)) (Linear.const right)]

theorem zeroRows_spec (s : Site) :
    Encodes (zeroRows s) (fun _ v _ => dot v s = 0) := by
  intro d u
  rw [zeroRows,Linear.holds_eq]
  simp

theorem gapRows_spec (s : Site) (den left right : Int) :
    Encodes (gapRows s den left right)
      (fun d v _ => d*left < den*dot v s ∧ den*dot v s < d*right) := by
  intro d u
  simp [gapRows,Int.mul_comm d]

theorem noRows_spec : Encodes [] (fun _ _ _ => True) := by
  intro d u
  simp

theorem Encodes.append {s t : Linear.System} {A B : Int → Site → Int → Prop}
    (hs : Encodes s A) (ht : Encodes t B) :
    Encodes (s ++ t) (fun d v a => A d v a ∧ B d v a) := by
  intro d u
  rw [Linear.holds_append,hs d u,ht d u]

def Lateral (f : Alt.Face) (b : Field) (σ : Int) (l : Template) : Prop :=
  Valid b l ∧ ∃ (v : Site) (d : Int), 0 < d ∧ Member f.p f.q l v d ∧
    0 < σ * (dot v f.t - d*f.m)

def lateralTest (f : Alt.Face) (b : Field) (σ : Int) (l : Template) : Bool :=
  validTest b f.p f.q l && memberTest f.p f.q l (moveRows f σ)

theorem lateralTest_iff (per : Axial b f.p f.q) (hl : TPeriodic f.p f.q l) (σ : Int) :
    lateralTest f b σ l = true ↔ Lateral f b σ l := by
  rw [lateralTest,Bool.and_eq_true,validTest_iff f.hp f.hq per hl,
    memberTest_iff f.hp f.hq hl (moveRows_spec f σ)]
  constructor
  · rintro ⟨valid,d,v,_,hd,sgn,mem⟩
    exact ⟨valid,v,d,hd,mem,sgn⟩
  · rintro ⟨valid,v,d,hd,mem,sgn⟩
    exact ⟨valid,d,v,0,hd,sgn,mem⟩

theorem Lateral.perturb (h : Lateral f b σ l) (hl : TPeriodic f.p f.q l)
    (fit : Fits l k F) : f.Perturb b F k (fun _ => True) σ := by
  obtain ⟨valid,v,d,hd,mem,sgn⟩ := h
  exact ⟨l,v,d,hl,fun x _ => valid x,fit,hd,mem,sgn⟩

def faceLimit (f : Alt.Face) : Nat := Scaled.limit f.p f.q (speedLimit f)

theorem perturb_scan (hk : 0 < k) (ha : Affine f.p f.q v F) (inter : Interior f v k)
    (pt : f.Perturb b F k (fun _ => True) σ) {test : Template → Bool}
    (ok : ∀ l, TPeriodic f.p f.q l → Lateral f b σ l → Fits l k F → test l = true) :
    templateScan f.p f.q (faceLimit f) test = true := by
  obtain ⟨l,u,d,hl,valid,fit,hd,mem,sgn⟩ := pt
  have val : Valid b l := fun x => valid x trivial
  refine templateScan_full f.hp f.hq hk ha (inter.bound hk) hl val fit ?_
  intro m hm same
  exact ok m hm ⟨same.valid val,u,d,hd,same.member mem,sgn⟩ (same.fits fit)

def jointTest (f : Alt.Face) (l m : Template) (s : Linear.System) : Bool :=
  memberTest f.p f.q (joint 1 l m) (faceRows f ++ s)

theorem jointTest_iff {s : Linear.System} {A : Int → Site → Prop}
    (hl : TPeriodic f.p f.q l) (hm : TPeriodic f.p f.q m)
    (spec : Encodes s (fun d v _ => A d v)) :
    jointTest f l m s = true ↔
      ∃ (v : Site) (F : Signed) (k : Int), 0 < k ∧ Affine f.p f.q v F ∧ Interior f v k ∧
        A k v ∧ Fits l k F ∧ Fits m k F := by
  rw [jointTest,memberTest_iff f.hp f.hq (joint_periodic hl hm 1) ((faceRows_spec f).append spec)]
  constructor
  · rintro ⟨k,v,_,hk,⟨inter,hA⟩,F,ha,fit⟩
    rw [joint_fits _ hk,Int.mul_one] at fit
    exact ⟨v,F,k,hk,ha,inter,hA,fit⟩
  · rintro ⟨v,F,k,hk,ha,inter,hA,fl,fm⟩
    refine ⟨k,v,0,hk,⟨inter,hA⟩,F,ha,?_⟩
    rw [joint_fits _ hk,Int.mul_one]
    exact ⟨fl,fm⟩

def specialTest (f : Alt.Face) (den left right : Int) (l : Template) : Bool :=
  decide (f.m = 0) &&
    (jointTest f l l (zeroRows f.s) || jointTest f l l (gapRows f.s den left right))

theorem specialTest_iff (c : f.Rates b D) (hl : TPeriodic f.p f.q l) :
    specialTest f c.den c.left c.right l = true ↔
    ∃ (v : Site) (F : Signed) (k : Int), 0 < k ∧ Affine f.p f.q v F ∧ Interior f v k ∧
      f.Special c v k ∧ Fits l k F := by
  rw [specialTest,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,
    jointTest_iff hl hl (zeroRows_spec f.s),
    jointTest_iff hl hl (gapRows_spec f.s c.den c.left c.right)]
  constructor
  · rintro ⟨hm,h|h⟩
    · obtain ⟨v,F,k,hk,ha,inter,zero,fit,_⟩ := h
      exact ⟨v,F,k,hk,ha,inter,⟨hm,.inl zero⟩,fit⟩
    · obtain ⟨v,F,k,hk,ha,inter,gap,fit,_⟩ := h
      exact ⟨v,F,k,hk,ha,inter,⟨hm,.inr gap⟩,fit⟩
  · rintro ⟨v,F,k,hk,ha,inter,⟨hm,zero|gap⟩,fit⟩
    · exact ⟨hm,.inl ⟨v,F,k,hk,ha,inter,zero,fit,fit⟩⟩
    · exact ⟨hm,.inr ⟨v,F,k,hk,ha,inter,gap,fit,fit⟩⟩

def Regular (c : f.Rates b D) : Prop :=
  ∃ (v : Site) (F : Signed) (k : Int), 0 < k ∧ Affine f.p f.q v F ∧ Interior f v k ∧
    f.Perturb b F k (fun _ => True) 1 ∧
      (f.Special c v k ∨ f.Perturb b F k (fun _ => True) (-1))

def regularTest (f : Alt.Face) (b : Field) (den left right : Int) : Bool :=
  templateScan f.p f.q (faceLimit f) fun l =>
    lateralTest f b 1 l &&
    (specialTest f den left right l ||
      templateScan f.p f.q (faceLimit f) fun m =>
        lateralTest f b (-1) m && jointTest f l m [])

theorem regularTest_iff (per : Axial b f.p f.q) (c : f.Rates b D) :
    regularTest f b c.den c.left c.right = true ↔ Regular c := by
  unfold regularTest
  constructor
  · intro test
    obtain ⟨l,hl,result⟩ := templateScan_sound test
    rw [Bool.and_eq_true,lateralTest_iff per hl,Bool.or_eq_true,specialTest_iff c hl] at result
    rcases result with ⟨up,⟨v,F,k,hk,ha,inter,sp,fit⟩|down⟩
    · exact ⟨v,F,k,hk,ha,inter,up.perturb hl fit,.inl sp⟩
    · obtain ⟨m,hm,part⟩ := templateScan_sound down
      rw [Bool.and_eq_true,lateralTest_iff per hm,jointTest_iff hl hm noRows_spec] at part
      obtain ⟨dn,v,F,k,hk,ha,inter,_,fl,fm⟩ := part
      exact ⟨v,F,k,hk,ha,inter,up.perturb hl fl,.inr (dn.perturb hm fm)⟩
  · rintro ⟨v,F,k,hk,ha,inter,up,down⟩
    refine perturb_scan hk ha inter up ?_
    intro l hl st fit
    rw [Bool.and_eq_true,lateralTest_iff per hl,Bool.or_eq_true,specialTest_iff c hl]
    refine ⟨st,?_⟩
    rcases down with sp|dn
    · exact .inl ⟨v,F,k,hk,ha,inter,sp,fit⟩
    · refine Or.inr (perturb_scan hk ha inter dn ?_)
      intro m hm st' fm
      rw [Bool.and_eq_true,lateralTest_iff per hm,jointTest_iff hl hm noRows_spec]
      exact ⟨st',v,F,k,hk,ha,inter,trivial,fit,fm⟩

end Arena.Finite
