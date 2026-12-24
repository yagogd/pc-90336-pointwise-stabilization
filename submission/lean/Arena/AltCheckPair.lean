import Arena.AltCheckTop
import Arena.FinitePass
import Arena.AltBands
import Arena.PointComponents

/-! Pairing independently certified cylinder bounds. The common
denominator is the product of the two proposed denominators. -/
namespace Arena.Alt.Face
open Arena.Slope

abbrev Fraction := Int × Int

def rawDen (r z : Fraction) := r.2*z.2
def rawRight (r z : Fraction) := r.1*z.2
def rawLeft (r z : Fraction) := (-z.1)*r.2

structure Chosen (f : Face) (b : Field) (r z : Fraction) : Prop where
  up : r ∈ Finite.rateList f.p f.q f.t f.hi.toNat
  down : z ∈ Finite.rateList f.p f.q (Point.neg f.t) (-f.lo).toNat
  stop : ¬ Pass b f.p f.q f.t r.1 r.2
  stop' : ¬ Pass b f.p f.q (Point.neg f.t) z.1 z.2

def pairScan (f : Face) (b : Field) (test : Fraction → Fraction → Bool) : Bool :=
  (Finite.rateList f.p f.q f.t f.hi.toNat).any fun r =>
    !Finite.passTest b f.p f.q f.t r.1 r.2 &&
      (Finite.rateList f.p f.q (Point.neg f.t) (-f.lo).toNat).any fun z =>
        !Finite.passTest b f.p f.q (Point.neg f.t) z.1 z.2 && test r z

variable {f : Face} {b : Field} {r z : Fraction} {D D₀ : Nat} {n k m d : Int}

theorem checked_frame (f : Face) : Frame f.p f.q f.t f.s := ⟨f.hp,f.hq,f.orientation⟩

theorem checked_reverse (f : Face) : Frame f.p f.q (Point.neg f.t) (Point.neg f.s) := by
  refine ⟨f.hp,f.hq,?_⟩
  simpa only [Point.neg,determinant,Int.neg_mul,Int.mul_neg,Int.neg_neg] using f.orientation

private theorem stopped {t : Site} (per : Axial b f.p f.q) (hp : 0 < k) :
    Finite.passTest b f.p f.q t n k = false ↔ ¬ Pass b f.p f.q t n k := by
  rw [←Finite.passTest_iff f.hp f.hq per t n hp]
  exact ⟨fun h e => by simp [e] at h,fun h => Bool.eq_false_iff.mpr h⟩

theorem pairScan_iff (per : Axial b f.p f.q) {test : Fraction → Fraction → Bool} :
    f.pairScan b test = true ↔ ∃ r z, f.Chosen b r z ∧ test r z = true := by
  simp only [pairScan,List.any_eq_true,Bool.and_eq_true,Bool.not_eq_true']
  constructor
  · rintro ⟨r,up,h,z,dn,h',yes⟩
    exact ⟨r,z,⟨up,dn,(stopped per (Finite.rateList_bounds up).1).mp h,
      (stopped per (Finite.rateList_bounds dn).1).mp h'⟩,yes⟩
  rintro ⟨r,z,⟨up,dn,h,h'⟩,yes⟩
  exact ⟨r,up,(stopped per (Finite.rateList_bounds up).1).mpr h,z,dn,
    (stopped per (Finite.rateList_bounds dn).1).mpr h',yes⟩

theorem Chosen.signs (ok : f.Chosen b r z) :
    0 < rawDen r z ∧ rawLeft r z ≤ 0 ∧ 0 ≤ rawRight r z := by
  obtain ⟨h1,h2,_⟩ := Finite.rateList_bounds ok.up
  obtain ⟨h3,h4,_⟩ := Finite.rateList_bounds ok.down
  exact ⟨Int.mul_pos h1 h3,by
    rw [rawLeft,Int.neg_mul]; have := Int.mul_nonneg h4 (Int.le_of_lt h1); omega,
    Int.mul_nonneg h2 (Int.le_of_lt h3)⟩

private theorem reverse_increment (f : Face) (x : Site) (j : Int) :
    scroll f.p f.q (Point.neg f.s) (shift x (times j f.S')) j = x := by
  rw [scroll_shift]
  apply Prod.ext <;> simp only [shift,times,Point.neg,S',lattice] <;> grind

private theorem Chosen.bound (ok : f.Chosen b r z) (per : Axial b f.p f.q) (D : Nat) :
    ∃ B : Nat, ∀ G, Physical b G → Cyl f.T G → SlopeBound G D →
      ∀ x j, 0 ≤ j →
      rawLeft r z*j - B ≤ rawDen r z*(G (shift x (times j f.S')) - G x) ∧
      rawDen r z*(G (shift x (times j f.S')) - G x) ≤ rawRight r z*j + B := by
  obtain ⟨hk,hn,_⟩ := Finite.rateList_bounds ok.up
  obtain ⟨hd,hm,_⟩ := Finite.rateList_bounds ok.down
  obtain ⟨U,up⟩ := f.checked_frame.rise per hn hk D ok.stop
  obtain ⟨L,down⟩ := f.checked_reverse.rise per hm hd D ok.stop'
  refine ⟨z.2.natAbs*U+r.2.natAbs*L,?_⟩
  intro G ph cy sl x j hj
  have cy' : Cyl (lattice f.p f.q (Point.neg f.t)) G := by
    have e : lattice f.p f.q (Point.neg f.t) = (-f.T.1,-f.T.2) := by
      simp only [T,lattice,Point.neg,Int.neg_mul]
    rw [e]
    exact cy.neg
  have pos := up G ph cy sl x j hj
  have neg := down G ph cy' sl (shift x (times j f.S')) j hj
  rw [scroll_shift] at pos
  rw [reverse_increment] at neg
  have hi := Int.mul_le_mul_of_nonneg_left pos (Int.le_of_lt hd)
  have lo := Int.mul_le_mul_of_nonneg_left neg (Int.le_of_lt hk)
  rw [← Int.mul_assoc,Int.mul_comm z.2 r.2,Int.mul_add,←Int.mul_assoc,
    Int.mul_comm z.2 r.1] at hi
  rw [←Int.mul_assoc,Int.mul_add,←Int.mul_assoc,Int.mul_comm r.2 z.1,
    show G x-G (shift x (times j f.S')) = -(G (shift x (times j f.S'))-G x) by omega,
    Int.mul_neg] at lo
  have pu : (0:Int) ≤ z.2*U := Int.mul_nonneg (Int.le_of_lt hd) (Int.natCast_nonneg U)
  have pl : (0:Int) ≤ r.2*L := Int.mul_nonneg (Int.le_of_lt hk) (Int.natCast_nonneg L)
  rw [Int.natCast_add,Int.natCast_mul,Int.natCast_mul,show (z.2.natAbs:Int) = z.2 by omega,
    show (r.2.natAbs:Int) = r.2 by omega,rawLeft,rawDen,rawRight,Int.neg_mul,Int.neg_mul]
  change _ ≤ r.2*z.2*(G (shift x (times j (lattice f.p f.q f.s))) - G x) ∧ _
  unfold S' at lo ⊢
  omega

def Chosen.rates (ok : f.Chosen b r z) (per : Axial b f.p f.q) (D : Nat) : f.Rates b D :=
  ⟨rawDen r z,rawLeft r z,rawRight r z,ok.signs.1,ok.signs.2.1,ok.signs.2.2,
    fun _ => ok.bound per D⟩

def positiveRates (f : Face) (b : Field) (D : Nat) (hm : 0 < f.m) : f.Rates b D :=
  ⟨1,0,0,by decide,by decide,by decide,fun e => False.elim (Int.ne_of_gt hm e)⟩

theorem listed_pair (per : Axial b f.p f.q) (stable : Stable b) (grad : GradientBound b D₀)
    (upper : TopRate b f.p f.q f.t n k)
    (lower : TopRate b f.p f.q (Point.neg f.t) m d)
    (high : n ≤ k*f.hi) (low : m ≤ d*(-f.lo)) :
    ∃ r z, f.Chosen b r z ∧ rawRight r z*k = n*rawDen r z ∧
      rawLeft r z*d = (-m)*rawDen r z := by
  have h := Int.le_trans high (Int.mul_le_mul_of_nonneg_left
    (show f.hi ≤ (f.hi.toNat:Int) by omega) (Int.le_of_lt upper.2.1))
  have l := Int.le_trans low (Int.mul_le_mul_of_nonneg_left
    (show -f.lo ≤ ((-f.lo).toNat:Int) by omega) (Int.le_of_lt lower.2.1))
  obtain ⟨r,hr,er,sr⟩ := upper.listed f.checked_frame stable per grad h
  obtain ⟨z,hz,ez,sz⟩ := lower.listed f.checked_reverse stable per grad l
  refine ⟨r,z,⟨hr,hz,sr,sz⟩,?_,?_⟩
  · rw [rawRight,rawDen,show r.1*z.2*k = r.1*k*z.2 by grind,er,Int.mul_assoc]
  · rw [rawLeft,rawDen,show (-z.1)*r.2*d = -(z.1*d)*r.2 by grind,ez]
    grind

end Arena.Alt.Face
