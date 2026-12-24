import Arena.AltCheckPair
import Arena.FiniteShadow
import Arena.PointPolygon

/-! Face and double-axis tests. Sufficiency uses only the stopped
cylinder rates returned by the scan. Completeness uses the actual maxima,
possibly represented with different denominators. -/
namespace Arena.Alt.Face
open Arena.Slope

def faceTest (f : Face) (b : Field) (D : Nat) : Bool :=
  if f.m = 0 then f.pairScan b fun r z =>
    !Finite.violationTest f b D (rawDen r z) (rawLeft r z) (rawRight r z)
  else !Finite.violationTest f b D 1 0 0

def doubleTest (f : Face) (b : Field) (hi : Bool) : Bool :=
  if f.m = 0 then f.pairScan b fun r z =>
    if hi then decide (rawRight r z < rawDen r z*f.hi)
    else decide (rawDen r z*f.lo < rawLeft r z)
  else true

variable {f : Face} {b : Field} {D D₀ : Nat} {n k m d : Int} {hi : Bool}

theorem faceTest_sound (per : Axial b f.p f.q) (yes : f.faceTest b D = true) :
    Point.Checked b D f := by
  rw [faceTest] at yes
  split at yes
  next =>
    obtain ⟨r,z,ok,good⟩ := (pairScan_iff per).mp yes
    refine ⟨ok.rates per D,?_⟩
    intro err
    have := Finite.violationTest_complete per (ok.rates per D) err
    simp only [Chosen.rates] at this
    simp [this] at good
  next hm =>
    have h : 0 < f.m := by have := f.nonneg; omega
    refine ⟨f.positiveRates b D h,?_⟩
    intro err
    have := Finite.violationTest_complete per (f.positiveRates b D h) err
    simp only [positiveRates] at this
    simp [this] at yes

theorem doubleTest_sound (D : Nat) (per : Axial b f.p f.q) (yes : f.doubleTest b hi = true) :
    0 < f.m ∨ (f.m=0 ∧ ∃ c : f.Rates b D,
      if hi then c.right < c.den*f.hi else c.den*f.lo < c.left) := by
  rw [doubleTest] at yes
  split at yes
  next hm =>
    obtain ⟨r,z,ok,good⟩ := (pairScan_iff per).mp yes
    refine Or.inr ⟨hm,ok.rates per D,?_⟩
    cases hi <;> simpa only [Chosen.rates,Bool.false_eq_true,ite_true,ite_false,
      decide_eq_true_eq] using good
  next hm => exact Or.inl (by have := f.nonneg; omega)

theorem faceTest_positive (per : Axial b f.p f.q) (hm : 0 < f.m)
    (no : ∀ c : f.Rates b D, ¬ f.Violation c) : f.faceTest b D = true := by
  rw [faceTest,ite_eq_right (Int.ne_of_gt hm),Bool.not_eq_true',Bool.eq_false_iff]
  exact fun h => no _ (Finite.violationTest_sound per (f.positiveRates b D hm) h)

theorem doubleTest_positive (b : Field) (hi : Bool) (hm : 0 < f.m) :
    f.doubleTest b hi = true := by rw [doubleTest,ite_eq_right (Int.ne_of_gt hm)]

theorem faceTest_zero (per : Axial b f.p f.q) (stable : Stable b) (grad : GradientBound b D₀)
    (hm : f.m = 0) (upper : TopRate b f.p f.q f.t n k)
    (lower : TopRate b f.p f.q (Point.neg f.t) m d)
    (high : n ≤ k*f.hi) (low : m ≤ d*(-f.lo))
    (no : ∀ c : f.Rates b D, c.right*k = n*c.den → c.left*d = (-m)*c.den → ¬ f.Violation c) :
    f.faceTest b D = true := by
  obtain ⟨r,z,ok,er,ez⟩ := listed_pair per stable grad upper lower high low
  rw [faceTest,ite_eq_left hm,pairScan_iff per]
  refine ⟨r,z,ok,?_⟩
  rw [Bool.not_eq_true',Bool.eq_false_iff]
  exact fun h => no (ok.rates per D) er ez (Finite.violationTest_sound per (ok.rates per D) h)

private theorem ratio_lt {x y k a d : Int} (hk : 0 < k) (hd : 0 < d)
    (eq : x*k = y*d) (lt : y < k*a) : x < d*a := by
  have cmp := Int.mul_lt_mul_of_pos_right lt hd
  rw [←eq,show k*a*d = d*a*k by grind] at cmp
  exact Int.lt_of_not_ge (fun h => Int.not_le_of_gt cmp
    (Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hk)))

theorem doubleTest_zero (per : Axial b f.p f.q) (stable : Stable b) (grad : GradientBound b D₀)
    (hm : f.m = 0) (upper : TopRate b f.p f.q f.t n k)
    (lower : TopRate b f.p f.q (Point.neg f.t) m d)
    (high : n ≤ k*f.hi) (low : m ≤ d*(-f.lo))
    (strict : if hi then n < k*f.hi else m < d*(-f.lo)) : f.doubleTest b hi = true := by
  obtain ⟨r,z,ok,er,ez⟩ := listed_pair per stable grad upper lower high low
  rw [doubleTest,ite_eq_left hm,pairScan_iff per]
  refine ⟨r,z,ok,?_⟩
  cases hi
  · have eq : (-rawLeft r z)*d = m*rawDen r z := by
      rw [Int.neg_mul,ez,Int.neg_mul,Int.neg_neg]
    have h := ratio_lt lower.2.1 ok.signs.1 eq (show m < d*(-f.lo) from strict)
    rw [Int.mul_neg] at h
    simp only [Bool.false_eq_true,ite_false,decide_eq_true_eq]
    omega
  · simp only [ite_true,decide_eq_true_eq]
    exact ratio_lt upper.2.1 ok.signs.1 er strict

#print axioms faceTest_sound
#print axioms faceTest_zero
#print axioms doubleTest_sound
#print axioms doubleTest_zero

end Arena.Alt.Face
