import Arena.TiltTriangle

/-! A transverse crossing strictly inside the base of a nondegenerate
triangle enters the strict interior. Consequently the entire template,
including both ends of the crossing, contributes linked increments. -/
namespace Arena.Slope

def Shares (b : Field) (p q : Nat) (v w : Site) : Prop :=
  ∃ l, TPeriodic p q l ∧ Valid b l ∧ IntegerCell p q l v ∧ IntegerCell p q l w

def HasArea (b : Field) (p q : Nat) : Prop :=
  ∃ v w, Linked b p q v ∧ Linked b p q w ∧ determinant v w ≠ 0

def translateTemplate (l : Template) (a : Site) : Template :=
  fun x y => l x y + (dot a y-dot a x)

variable {b : Field} {p q D r : Nat} {s t x y v w a z i e : Site}
  {F H d : Signed} {l : Template} {k c A B : Int}

theorem Shares.slide (sh : Shares b p q v w) (u : Site) :
    Shares b p q (shift v (times (radial p q) u)) (shift w (times (radial p q) u)) := by
  obtain ⟨l,pl,vl,mv,mw⟩ := sh
  let a := times 2 (liftSlope p q u)
  have eq : fullSlope p q a = times (radial p q) u := by
    simp only [fullSlope,a,liftSlope,radial,Int.natCast_mul,show ((2:Nat):Int) = 2 from rfl,times]
    grind
  have act (z : Site) (m : IntegerCell p q l z) :
      IntegerCell p q (translateTemplate l a) (shift z (times (radial p q) u)) := by
    obtain ⟨g,ag,fg⟩ := m
    rw [← eq]
    refine ⟨_,ag.add (affine_dot p q a),?_⟩
    intro x y he
    have := fg x y he
    dsimp only [translateTemplate]; omega
  refine ⟨_,?_,?_,act v mv,act w mw⟩
  · intro x y i h
    unfold translateTemplate
    rw [pl x y i h,inc_move (affine_dot p q a)]
  · intro x
    have h := vl x
    simp only [ValidAt,translateTemplate,dot,E,W,N,S,Int.mul_add,Int.mul_sub,Int.mul_one] at h ⊢
    omega

theorem Shares.diameter (sh : Shares b p q v w) (hp : 0 < p) (hq : 0 < q) :
    Within (vec v w) (span p q) := by
  obtain ⟨_,_,vl,mv,mw⟩ := sh
  exact mv.dist mw hp hq vl

theorem HasArea.other (h : HasArea b p q) (ne : x ≠ O) :
    ∃ z, Linked b p q z ∧ determinant x z ≠ 0 := by
  obtain ⟨v,w,lv,lw,det⟩ := h
  by_cases a : determinant x v = 0
  · refine ⟨w,lw,fun c => ?_⟩
    have r := det_resolve v w x
    rw [c,show determinant v x = 0 by unfold determinant at a ⊢; grind,times_zero,times_zero,shift_O] at r
    exact times_ne det ne r
  · exact ⟨v,lv,a⟩

theorem axis_member (mv : IntegerCell p q l v) (mw : IntegerCell p q l w)
    (pv : 0 < dot e v) (vx : dot e v < dot e x) (pw : 0 < dot e w) (wx : dot e w < dot e x)
    (a : 0 < determinant x v) (c : determinant x w < 0) :
    ∃ A k, 0 < A ∧ A < k ∧ Member p q l (times A x) k := by
  let S := - determinant x w
  let T := determinant x v
  let U := shift (times S v) (times T w)
  have hs : 0 < S := by dsimp [S]; omega
  have ht : 0 < T := a
  have du : determinant x U = 0 := by
    dsimp only [U]; rw [det_linear]; dsimp only [S,T]; grind
  have lift := (Member.scale mv (Int.le_of_lt hs)).add (Member.scale mw (Int.le_of_lt ht))
  rw [Int.mul_one,Int.mul_one] at lift
  have scale := lift.scale (show 0 ≤ dot e x by omega)
  rw [det_scalar e du] at scale
  refine ⟨_,_,?_,?_,scale⟩
  · dsimp only [U]; rw [dot_shift,dot_times,dot_times]
    exact Int.add_pos (Int.mul_pos hs pv) (Int.mul_pos ht pw)
  · dsimp only [U]; rw [dot_shift,dot_times,dot_times,Int.mul_comm (dot e x),Int.add_mul]
    exact Int.add_lt_add (Int.mul_lt_mul_of_pos_left vx hs) (Int.mul_lt_mul_of_pos_left wx ht)

theorem chord_enters (lx : Linked b p q x) (lz : Linked b p q z)
    (det : determinant x z ≠ 0) (mv : IntegerCell p q l v) (mw : IntegerCell p q l w)
    (pv : 0 < dot e v) (vx : dot e v < dot e x) (pw : 0 < dot e w) (wx : dot e w < dot e x)
    (a : 0 < determinant x v) (c : determinant x w < 0) :
    ∃ r k, 0 < k ∧ Member p q l r k ∧ Inner b p q r k := by
  obtain ⟨A,k,ha,le,base⟩ := axis_member mv mw pv vx pw wx a c
  by_cases h : 0 < determinant x z
  · exact Inner.from_base lx lz det base ha le mv (Int.mul_pos h a)
  · exact Inner.from_base lx lz det base ha le mw (Int.mul_pos_of_neg_of_neg (by omega) c)

theorem Shares.enter (sh : Shares b p q v w) (u : Setting b p q D d)
    (area : HasArea b p q) (lx : Linked b p q x)
    (pv : 0 < dot e v) (vx : dot e v < dot e x) (pw : 0 < dot e w) (wx : dot e w < dot e x)
    (h : determinant x v * determinant x w < 0) : Linked b p q v ∧ Linked b p q w := by
  have ne : x ≠ O := fun eq => by rw [eq,dot_zero] at vx; omega
  obtain ⟨z,lz,det⟩ := area.other ne
  obtain ⟨l,pl,vl,mv,mw⟩ := sh
  have ex : ∃ r k, 0 < k ∧ Member p q l r k ∧ Inner b p q r k := by
    by_cases a : 0 < determinant x v
    · have c : determinant x w < 0 := by
        apply Int.lt_of_not_ge; intro h0
        have := Int.mul_nonneg (Int.le_of_lt a) h0; omega
      exact chord_enters lx lz det mv mw pv vx pw wx a c
    · have c : 0 < determinant x w := by
        apply Int.lt_of_not_ge; intro h0
        have := Int.mul_nonneg_of_nonpos_of_nonpos (show determinant x v ≤ 0 by omega) h0
        omega
      have ha : determinant x v ≠ 0 := fun eq => by rw [eq,Int.zero_mul] at h; omega
      exact chord_enters lx lz det mw mv pw wx pv vx c (by omega)
  obtain ⟨r,k,hk,m,hi⟩ := ex
  exact ⟨hi.include u hk pl vl m mv,hi.include u hk pl vl m mw⟩

end Arena.Slope
