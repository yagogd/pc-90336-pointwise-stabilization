import Arena.FiniteBound

/-! The finite phase quantifier ranges over every normalized affine profile,
with no recurrence, effectiveness or sign restriction on its residual. A
separate test requires exact nonnegative residuals when a physical
representative is needed. -/

namespace Arena.Finite

open Slope

variable {b c : Field} {p q : Nat} {v x : Site} {f : Signed}

def bias (M : Nat) (f : Signed) : Field := fun x => (f x + M).toNat
def unbias (M : Nat) (a : Field) : Signed := fun x => (a x : Int) - M

def fromLabels (p q : Nat) (v : Site) (a : Field) : Signed :=
  phase p q v (unbias (profileBound p q v) a)

theorem fromLabels_affine (hp : 0 < p) (hq : 0 < q) (v : Site) (a : Field) :
    Affine p q v (fromLabels p q v a) :=
  affine_phase hp hq v _

theorem labels_surjective (hp : 0 < p) (hq : 0 < q) (ha : Affine p q v f)
    (hf : Good b f) (zero : f O = 0) :
    ∃ a ∈ labelTables (2 * profileBound p q v) (residuesBox p q), fromLabels p q v a = f := by
  let M := profileBound p q v
  obtain ⟨a,ma,eq⟩ := table_exists (bias M f) (2*M) (residuesBox p q)
  refine ⟨a,ma,?_⟩
  funext x
  have hx := repOf_mem hp hq x
  have bd := profile_bound hp hq ha hf zero hx
  have read : unbias M a (repOf p q x) = f (repOf p q x) := by
    unfold unbias
    rw [eq _ hx]
    dsimp only [bias,M]
    omega
  exact (congrArg (fun z => z + dot v (cell p q x)) read).trans (ha.expand hp hq x).symm

theorem res_rep (per : Axial b p q) (hp : 0 < p) (hq : 0 < q)
    (ha : Affine p q v f) (x : Site) :
    res b f (repOf p q x) = res b f x :=
  (ha.res per _ (cell p q x)).symm.trans (congrArg _ (move_rep hp hq x))

theorem all_res_iff (per : Axial b p q) (hp : 0 < p) (hq : 0 < q)
    (ha : Affine p q v f) (P : Int → Prop) :
    (∀ x ∈ residuesBox p q, P (res b f x)) ↔ ∀ x, P (res b f x) := by
  constructor
  · intro test x
    rw [← res_rep per hp hq ha x]
    exact test _ (repOf_mem hp hq x)
  · exact fun h x _ => h x

def phaseCheck (b : Field) (p q : Nat) (f : Signed) : Bool :=
  decide (f O = 0) && (residuesBox p q).all (fun x => decide (res b f x ≤ 3))

theorem phaseCheck_iff (per : Axial b p q) (hp : 0 < p) (hq : 0 < q)
    (ha : Affine p q v f) : phaseCheck b p q f = true ↔ Good b f ∧ f O = 0 := by
  simp only [phaseCheck,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,
    good_res_iff,all_res_iff per hp hq ha (fun z => z ≤ 3)]
  exact and_comm

def phaseScan (b : Field) (p q : Nat) (v : Site) (test : Signed → Bool) : Bool :=
  (labelTables (2 * profileBound p q v) (residuesBox p q)).any fun a =>
    let f := fromLabels p q v a
    phaseCheck b p q f && test f

theorem phaseScan_iff (per : Axial b p q) (hp : 0 < p) (hq : 0 < q)
    (v : Site) (test : Signed → Bool) :
    phaseScan b p q v test = true ↔
      ∃ f, Affine p q v f ∧ Good b f ∧ f O = 0 ∧ test f = true := by
  simp only [phaseScan,List.any_eq_true,Bool.and_eq_true]
  constructor
  · rintro ⟨a,_,pass,ht⟩
    have ha := fromLabels_affine hp hq v a
    obtain ⟨hf,zero⟩ := (phaseCheck_iff per hp hq ha).mp pass
    exact ⟨_,ha,hf,zero,ht⟩
  · rintro ⟨f,ha,hf,zero,ht⟩
    obtain ⟨a,ma,e⟩ := labels_surjective hp hq ha hf zero
    refine ⟨a,ma,?_⟩
    rw [e]
    exact ⟨(phaseCheck_iff per hp hq ha).mpr ⟨hf,zero⟩,ht⟩

def goodTest (b : Field) (p q : Nat) (v : Site) :=
  phaseScan b p q v (fun _ => true)

theorem goodTest_iff (per : Axial b p q) (hp : 0 < p) (hq : 0 < q) (v : Site) :
    goodTest b p q v = true ↔ GoodSlope b p q v := by
  rw [goodTest,phaseScan_iff per hp hq]
  constructor
  · rintro ⟨f,ha,hf,_⟩
    exact ⟨f,ha,hf⟩
  · rintro ⟨f,ha,hf⟩
    exact ⟨_,ha.plus (-f O),hf.plus (-f O),by omega,rfl⟩

def exactCheck (b : Field) (p q : Nat) (f : Signed) : Bool :=
  (residuesBox p q).all (fun x => decide (0 ≤ res b f x))

def asField (b : Field) (f : Signed) : Field := fun x => (res b f x).toNat

theorem asField_periodic (per : Axial b p q) (ha : Affine p q v f) :
    Axial (asField b f) p q :=
  fun x i j => congrArg Int.toNat (ha.res per x (i,j))

theorem asField_stable (hf : Good b f) : Stable (asField b f) := by
  intro x
  have := good_res_iff.mp hf x
  unfold asField
  omega

theorem exactCheck_iff (per : Axial b p q) (hp : 0 < p) (hq : 0 < q)
    (ha : Affine p q v f) :
    exactCheck b p q f = true ↔ ∀ x, (asField b f x : Int) = res b f x := by
  simp only [exactCheck,List.all_eq_true,decide_eq_true_eq,
    all_res_iff per hp hq ha (fun z => 0 ≤ z),asField]
  exact forall_congr' (fun x => by omega)

def representativeScan (b : Field) (p q : Nat) (v : Site) (test : Field → Bool) :=
  phaseScan b p q v fun f => exactCheck b p q f && test (asField b f)

theorem representativeScan_iff (per : Axial b p q) (hp : 0 < p) (hq : 0 < q)
    (v : Site) (test : Field → Bool) :
    representativeScan b p q v test = true ↔
      ∃ f c, Affine p q v f ∧ Stable c ∧ (∀ x, (c x : Int) = res b f x) ∧ test c = true := by
  rw [representativeScan,phaseScan_iff per hp hq]
  simp only [Bool.and_eq_true]
  constructor
  · rintro ⟨f,ha,hf,_,ex,ht⟩
    exact ⟨f,asField b f,ha,asField_stable hf,(exactCheck_iff per hp hq ha).mp ex,ht⟩
  · rintro ⟨f,c,ha,st,eq,ht⟩
    have hf : Good b f := good_res_iff.mpr (fun x => by rw [← eq x]; have := st x; omega)
    let g : Signed := fun x => f x + -f O
    have hg : Affine p q v g := ha.plus _
    have val (x : Site) : (c x : Int) = res b g x := by
      rw [eq x]
      simp only [res,g]
      omega
    have ec : asField b g = c := by
      funext x
      simp only [asField,← val,Int.toNat_natCast]
    refine ⟨g,hg,hf.plus _,by dsimp only [g]; omega,(exactCheck_iff per hp hq hg).mpr ?_,?_⟩
    · rw [ec]
      exact val
    · rwa [ec]

end Arena.Finite
