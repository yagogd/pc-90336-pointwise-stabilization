import Arena.TiltZero
import Arena.FiniteOffer
import Arena.FinitePhase

/-! A finite obstruction to the failure of recurrent normalization.
A single primary label suffices. Quotas are evaluated on the signed
residual, including at the negatively charged intermediate sites. -/
namespace Arena.Alt.Trace
open Arena.Point Arena.Slope Arena.Finite

def loss (G : Signed) (x : Site) : Field := fun y => if G x ≤ G y then 0 else 1

def climbs (a : Signed) (p q : Nat) (G : Signed) : Bool :=
  (residuesBox p q).all fun x => decide (a x + (incoming (loss G x) x : Int) ≤ 3)

def labelScan (a : Signed) (p q : Nat) (Y : Site) : Bool :=
  let s := residuesBox p q
  (labelTables (budget s (radius Y)) s).any fun h =>
    climbs a p q (primary p q Y (signed h))

def flatTest (b : Field) (p q : Nat) (i : Site) : Bool :=
  !(phaseScan b p q O fun f => labelScan (res b f) p q (neg (lattice p q i)))

variable {b : Field} {p q D : Nat} {Y i v : Site} {G a f : Signed}

theorem loss_eq (G : Signed) (x : Site) : loss G x = off (fun y => G x ≤ G y) := by
  funext y
  by_cases le : G x ≤ G y
  · rw [off_true le]; simp [loss,le]
  rw [off_false le]; simp [loss,le]

theorem loss_move (ag : Affine p q v G) (x j : Site) :
    incoming (loss G (moveBy p q j x)) (moveBy p q j x) = incoming (loss G x) x := by
  have eq (y : Site) : loss G (moveBy p q j x) (moveBy p q j y) = loss G x y := by
    simp only [loss,ag x j,ag y j,Int.add_le_add_iff_right]
  obtain ⟨e,w,n,s⟩ := move_succ p q j x
  simp only [incoming,e,w,n,s,eq]

theorem climbs_iff (hp : 0 < p) (hq : 0 < q) (per : ∀ x j, a (moveBy p q j x) = a x)
    (ag : Affine p q v G) :
    climbs a p q G = true ↔ ∀ x, SQuota a (fun y => G x ≤ G y) x := by
  simp only [climbs,List.all_eq_true,decide_eq_true_eq,SQuota,← loss_eq]
  constructor
  · intro test x
    have chk (z j : Site) (hz : z ∈ residuesBox p q) :
        a (moveBy p q j z) +
          (incoming (loss G (moveBy p q j z)) (moveBy p q j z) : Int) ≤ 3 := by
      rw [per,loss_move ag]
      exact test _ hz
    exact (move_rep hp hq x) ▸ chk _ (Slope.cell p q x) (repOf_mem hp hq x)
  exact fun h x _ => h x

theorem labelScan_of_free (hp : 0 < p) (hq : 0 < q) (free : FreePhase b p q f) (Y : Site) :
    labelScan (res b f) p q Y = true := by
  obtain ⟨H,⟨L,quota⟩,_⟩ := free O Y false
  let s := residuesBox p q
  obtain ⟨w,small,cmp⟩ := compress s (radius Y) H
  obtain ⟨h,mem,eq⟩ := table_exists w (budget s (radius Y)) s
  refine List.any_eq_true.mpr ⟨h,mem,?_⟩
  simp only [climbs,List.all_eq_true,decide_eq_true_eq,loss_eq]
  intro x _
  apply SQuota.mono (quota x trivial)
  intro y adj ok
  have hx := repOf_mem hp hq x
  have hy := repOf_mem hp hq y
  have diff : (projection Y y - projection Y x).natAbs ≤ radius Y := by
    have := projection_step Y adj
    have := projection_step Y adj.symm
    omega
  have le := (cmp _ hx _ hy _ diff).mp ok.2.1
  simp only [primary,signed,eq _ hx,eq _ hy,Nat.min_eq_left (small _ hx),
    Nat.min_eq_left (small _ hy)]
  omega

theorem flatTest_sound (hp : 0 < p) (hq : 0 < q) (per : Axial b p q)
    (stable : Stable b) (grad : GradientBound b D) (yes : flatTest b p q i = true) :
    ∃ f c, Affine p q O f ∧ PhaseData b c p q f ∧ Recurrent c := by
  apply zero_normalize stable hp hq per grad
  intro f af good free
  simp only [flatTest,Bool.not_eq_true',Bool.eq_false_iff] at yes
  apply yes
  apply (phaseScan_iff per hp hq _ _).mpr
  refine ⟨_,af.plus (-f O),good.plus (-f O),by omega,?_⟩
  have eq : res b (fun x => f x + -f O) = res b f := by funext x; simp only [res]; omega
  rw [eq]
  exact labelScan_of_free hp hq free _

theorem flatTest_complete (hp : 0 < p) (hq : 0 < q) (per : Axial b p q)
    (ne : i ≠ O) (bound : ∀ v, Linked b p q v → dot v i ≤ 0) : flatTest b p q i = true := by
  simp only [flatTest,Bool.not_eq_true',Bool.eq_false_iff]
  intro bad
  obtain ⟨f,af,_,_,found⟩ := (phaseScan_iff per hp hq _ _).mp bad
  obtain ⟨h,_,ok⟩ := List.any_eq_true.mp found
  let t := lattice p q i
  have ag := affine_primary p q (neg t) (signed h)
  rw [show neg (neg t) = t by simp [neg]] at ag
  have qt := (climbs_iff hp hq (af.res per) ag).mp ok
  have pos : 0 < dot (fullSlope p q t) i := by
    rw [← physical_as_index]
    exact norm_pos (lattice_ne hp hq ne)
  obtain ⟨w,mw,gt⟩ := quota_mate hp hq af ag qt pos
  exact Int.not_le_of_gt gt (flat_normal hp hq af bound w (.inr mw))

#print axioms flatTest_sound
#print axioms flatTest_complete
end Arena.Alt.Trace
