import Arena.FiniteLinear

/-! Reconstruction need not find or sort rational endpoints. When a new
lower bound fails, move up to it, adding one unit at a sufficiently fine
scale for a strict bound. All preceding lower bounds survive. Any upper
bound survives by its paired inequality and an integer margin estimate. -/

namespace Arena.Linear

abbrev Slot := Int × Int

def margin (a b : Int) (z : Slot) : Int := a*z.1 + z.2*b
def cut (p : Bool) (a b M : Int) : Slot := (-b*M + (if p then 1 else 0),a*M)

variable {a b c e M : Int} {p q : Bool} {z : Slot}

theorem Pass.nonneg_add (h : Pass p a) (hb : 0 ≤ b) : Pass p (a+b) := by
  obtain ⟨na,pa⟩ := h
  exact ⟨by omega,fun he => by have := pa he; omega⟩

theorem margin_cut (p : Bool) (a b c e M : Int) :
    margin c e (cut p a b M) = M*(a*e-c*b) + c*(if p then 1 else 0) := by
  unfold margin cut
  grind

theorem cut_positive (p : Bool) (b : Int) (ha : 0 < a) (hm : 0 < M) :
    0 < (cut p a b M).2 :=
  Int.mul_pos ha hm

theorem cut_hits (p : Bool) (b M : Int) (ha : 0 < a) :
    Pass p (margin a b (cut p a b M)) := by
  rw [margin_cut]
  cases p <;> simp [ha]

theorem cut_lower (ha : 0 < a) (hc : 0 < c) (hm : 0 < M) (hz : 0 < z.2)
    (miss : ¬ Pass p (margin a b z)) (old : Pass q (margin c e z)) :
    Pass q (margin c e (cut p a b M)) := by
  have nm : 0 ≤ -margin a b z := by
    apply Int.le_of_not_gt
    intro he
    exact miss (Pass.positive p (by omega))
  have neg : Pass false (-margin a b z) := (pass_false _).mpr nm
  have both := (old.mul ha).plus (neg.mul hc)
  have e0 : a*margin c e z + c*(-margin a b z) = z.2*(a*e-c*b) := by
    unfold margin
    grind
  rw [e0,Bool.or_false] at both
  rw [margin_cut]
  exact ((both.cancel hz).mul hm).nonneg_add (Int.mul_nonneg (by omega) (by split <;> omega))

theorem cut_upper (hm : 0 < M) (hc : -M < c)
    (paired : Pass (p || q) (a*e-c*b)) :
    Pass q (margin c e (cut p a b M)) := by
  rw [margin_cut]
  cases p with
  | false =>
    rw [Bool.false_or] at paired
    simpa using paired.mul hm
  | true =>
    have pos := paired.2 rfl
    have est := Int.mul_le_mul_of_nonneg_left (show 1 ≤ a*e-c*b by omega)
      (Int.le_of_lt hm)
    simp only [Int.mul_one] at est
    apply Pass.positive
    simp only [ite_true,Int.mul_one]
    omega

theorem start_upper (q : Bool) (hc : c < 0) (hm : 0 < M) (he : -M < e) :
    Pass q (margin c e (-M,1)) := by
  have est := Int.mul_le_mul_of_nonneg_right (show 1 ≤ -c by omega) (Int.le_of_lt hm)
  simp only [Int.one_mul,Int.neg_mul] at est
  apply Pass.positive
  simp only [margin,Int.mul_neg,Int.one_mul]
  omega

end Arena.Linear
