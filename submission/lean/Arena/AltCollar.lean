import Arena.AltTail
import Arena.AltRepeat

/-! A single finite test suffices at the rising end. The missing lower
half is supplied by the affine shadow itself. -/
namespace Arena.Alt.Face
open Arena.Slope

variable (f : Face)

def collar (k : Int) := k.natAbs + f.width + 1

structure Trial (b : Field) (k : Int) (g h : Signed) (i j c : Int) : Prop where
  cyl : Cyl f.T h
  start : (f.collar k : Int) ≤ i
  next : i < j
  drift : c ≤ 0
  same : ∀ x, (f.Y x).natAbs ≤ f.collar k → h x = g x
  ok : ∀ x, 0 ≤ f.Y x → f.Y x < j → At b h x
  seam : f.Seam h i j c

structure Law (g : Signed) (k e : Int) : Prop where
  cyl : Cyl f.T g
  rise : ∀ x l, g (f.tr x (l*k)) = g x + l*e

variable {f} {b : Field} {g h : Signed} {k e i j c : Int}

theorem roundLaw (f : Face) (hk : 0 < k) {G : Signed}
    (ag : Affine f.p f.q (times e f.indexY) G) : f.Law (fun x => ceil k (G x)) k e :=
  ⟨f.round_cyl ag,f.round_law hk ag⟩

private theorem residue_step (f : Face) (hk : 0 < k) (x : Site) :
    ∃ n : Int, 0 ≤ f.Y (f.tr x (n*k)) ∧ f.Y (f.tr x (n*k)) < k ∧
      (f.Y x < 0 → 0 ≤ n) := by
  refine ⟨-(f.Y x/k),?_⟩
  have b := Int.emod_add_mul_ediv (f.Y x) k
  have := Int.emod_nonneg (f.Y x) (Int.ne_of_gt hk)
  have := Int.emod_lt_of_pos (f.Y x) hk
  rw [Y_tr,Int.neg_mul,Int.mul_comm (f.Y x/k)]
  refine ⟨by omega,by omega,?_⟩
  intro neg
  have := (Int.ediv_lt_iff_lt_mul hk).mpr (show f.Y x < 0*k by omega)
  omega

theorem bounded_cylinder (cy : Cyl f.T h) (R : Nat) :
    ∃ K : Int, ∀ x, (f.Y x).natAbs ≤ R → h x ≤ K := by
  obtain ⟨K,hK⟩ := finite_signed_bound h (f.reach 0 R)
  refine ⟨K,?_⟩
  intro x hx
  have hr := f.slice_radius hx
  have := hK (f.slice x) (by unfold Box; unfold radius at hr; omega)
  rw [f.slice_eq cy] at this
  omega

theorem Law.below (law : f.Law g k e) (hk : 0 < k) (he : 0 ≤ e) :
    ∃ K : Int, ∀ x, f.Y x < 0 → g x ≤ K := by
  obtain ⟨K,hK⟩ := bounded_cylinder (f:=f) law.cyl k.natAbs
  refine ⟨K,?_⟩
  intro x hx
  obtain ⟨n,lo,hi,nn⟩ := residue_step f hk x
  have := hK (f.tr x (n*k)) (by omega)
  rw [law.rise] at this
  have := Int.mul_nonneg (nn hx) he
  omega

theorem Law.extend (law : f.Law g k e) (hk : 0 < k) (per : Axial b f.p f.q)
    (phys : Physical b h) (cyl : Cyl f.T h) (eq : ∀ x, f.Y x ≤ 0 → h x = g x) :
    f.BandLocal b g := by
  intro r
  let n := -(r:Int)
  refine ⟨_,(phys.move (f.tr_per per (n*k))).plus (-(n*e)),?_,?_⟩
  · intro x
    exact congrArg (· + -(n*e)) (f.tr_cyl cyl _ x)
  intro x hx
  have h := Int.mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) (Int.natCast_nonneg r)
  rw [Int.mul_one] at h
  have l : f.Y (f.tr x (n*k)) ≤ 0 := by rw [Y_tr]; unfold n; rw [Int.neg_mul]; omega
  change _ + _ = _
  rw [show shift x (times (n*k) f.S') = f.tr x (n*k) from rfl,eq _ l,law.rise]
  omega

theorem Trial.realize (tr : f.Trial b k g h i j c) (law : f.Law g k e)
    (hk : 0 < k) (he : 0 ≤ e) (per : Axial b f.p f.q) : f.BandLocal b g := by
  have a := tr.start
  unfold collar at a
  have l := tr.next
  have good : Good b g := by
    intro x
    obtain ⟨n,lo,hi,_⟩ := residue_step f hk x
    have ag : At b g (f.tr x (n*k)) := by
      apply (tr.ok _ lo (by omega)).lift (tr.same _ (by unfold collar; omega)).symm
      intro y hy
      have := f.Y_adj hy
      exact Int.le_of_eq (tr.same _ (by unfold collar; omega))
    exact transport (c:= -(n*e)) (f.tr_per per (n*k)) ag
      (by change g x = g (f.tr x (n*k)) + _; rw [law.rise]; omega)
      (fun y _ => by change g y = g (f.tr y (n*k)) + _; rw [law.rise]; omega)
  let u : Signed := fun x => if f.Y x < 0 then g x else h x
  have low (x : Site) (hx : f.Y x ≤ f.width) : u x = g x := by
    unfold u; split
    · rfl
    · exact tr.same x (by unfold collar; omega)
  have high (x : Site) (hx : -(f.width:Int) ≤ f.Y x) : u x = h x := by
    unfold u; split
    · exact (tr.same x (by unfold collar; omega)).symm
    · rfl
  have cu : Cyl f.T u := by
    intro x
    unfold u
    rw [Y_cyl,law.cyl,tr.cyl]
  have ok (x : Site) (hx : f.Y x < j) : At b u x := by
    by_cases small : f.Y x < 0
    · apply (good x).lift (low x (by omega))
      intro y hy; have := f.Y_adj hy
      exact Int.le_of_eq (low y (by omega)).symm
    apply (tr.ok x (by omega) hx).lift (high x (by omega))
    intro y hy; have := f.Y_adj hy
    exact Int.le_of_eq (high y (by omega)).symm
  have seam : f.Seam u i j c := by
    intro x hx
    rw [high _ (by rw [Y_tr]; omega),high _ (by rw [Y_tr]; omega),tr.seam x hx]
  have bd : ∃ K : Int, ∀ x, f.Y x < j → u x ≤ K := by
    obtain ⟨B,hB⟩ := law.below hk he
    obtain ⟨C,hC⟩ := bounded_cylinder (f:=f) tr.cyl j.natAbs
    refine ⟨max B C,?_⟩
    intro x hx
    unfold u
    split
    next neg => have := hB x neg; omega
    next => have := hC x (by omega); omega
  obtain ⟨v,pv,cv,eq⟩ := seam.continue_up per l (by omega) tr.drift cu ok bd
  exact law.extend hk per pv cv (fun x hx => (eq x (by omega)).trans (low x (by omega)))

end Arena.Alt.Face
