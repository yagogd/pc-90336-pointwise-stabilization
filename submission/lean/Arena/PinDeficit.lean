import Arena.PinJump

/-! Recover the finite jump from a strict end rate, then use the jump
itself to cap contacts. The height bound on a contact set need not be
uniform over the competing physical fields. Its input margin is uniform. -/
namespace Arena.Point
open Arena.Slope

variable {b : Field} {f : Face} {g h G : Signed} {v X w : Site}
  {D r : Nat} {hi : Bool} {V m : Int}

theorem strict_jump (c : f.Rates b D) (hm : f.m = 0)
    (strict : if hi then c.right < c.den*f.hi else c.den*f.lo < c.left)
    (grad : CylGradient b f.T D) :
    ∃ i : Int, f.Jump b (times i f.S') (i*EndRate f hi) := by
  obtain ⟨B,hB⟩ := c.bound hm
  let j := (B:Int)+1
  have hj : 0 ≤ j := by unfold j; omega
  have large : (B:Int) < j := by unfold j; omega
  cases hi
  · have s : c.den*f.lo < c.left := strict
    have cmp := Int.mul_le_mul_of_nonneg_right (show c.den*f.lo+1 ≤ c.left by omega) hj
    rw [Int.add_mul,Int.one_mul] at cmp
    refine ⟨j,fun G ph cy x => ?_⟩
    apply Int.lt_of_not_ge
    intro bad
    have d := Int.mul_le_mul_of_nonneg_left (show G (shift x (times j f.S')) - G x ≤ j*f.lo by
      change G (shift x (times j f.S')) ≤ G x+j*f.lo at bad; omega) (Int.le_of_lt c.den_pos)
    rw [Int.mul_comm j f.lo,←Int.mul_assoc] at d
    have := (hB G ph cy (cyl_slope grad ph cy) x j hj).1
    omega
  · have s : c.right < c.den*f.hi := strict
    have cmp := Int.mul_le_mul_of_nonneg_right (show c.right+1 ≤ c.den*f.hi by omega) hj
    rw [Int.add_mul,Int.one_mul] at cmp
    refine ⟨-j,fun G ph cy x => ?_⟩
    apply Int.lt_of_not_ge
    intro bad
    change G (f.tr x (-j)) ≤ G x+ -j*f.hi at bad
    rw [Int.neg_mul] at bad
    have u := Int.mul_le_mul_of_nonneg_left
      (show j*f.hi ≤ G x-G (f.tr x (-j)) by omega) (Int.le_of_lt c.den_pos)
    rw [Int.mul_comm j f.hi,←Int.mul_assoc] at u
    have e : shift (f.tr x (-j)) (times j f.S') = x := by
      change f.tr (f.tr x (-j)) j = x
      rw [Alt.Face.tr_tr,show -j+j = 0 by omega,Alt.Face.tr_zero]
    have := (hB G ph cy (cyl_slope grad ph cy) (f.tr x (-j)) j hj).2
    rw [e] at this
    omega

def JumpCaps (b : Field) (g : Signed) (X Y : Site) (d : Nat) : Prop :=
  ∀ h, Physical b h → ∀ r V, Ceiling (Cone X Y) g h r V →
    Capped (fun x => Contact (Cone X Y) g h r V x ∧ (r:Int)+d ≤ projection Y x) X

theorem Rim.jump_caps (rim : Rim f hi v) (af : Affine f.p f.q v g)
    (per : Axial b f.p f.q) (stable : Stable b) (grad : GradientBound b D) (hm : f.m = 0)
    (pos : if hi then 0 < f.hi else f.lo < 0) (tx : 0 < dot X f.T)
    (jump : f.Jump b w m) (shifted : ∀ x, g (shift x w) = g x + m) :
    JumpCaps b g X (faceAxis f hi) (projection (faceAxis f hi) w).natAbs := by
  have cg : Cyl f.T g := by
    intro x; have := af x f.t; rw [rim.1,hm,Int.add_zero] at this; exact this
  intro h ph r V ceil
  obtain ⟨u,G,tr,pg,_,dom,top⟩ := cone_trace stable (per.period f.t.1 f.t.2) ph
    (ph.local.slope grad) ceil (rim.side_lower af hm pos) cg tx (faceAxis_null f hi)
  have cap := (rim.simple_coercive af hm pos X).contacts (cone_nested _ _) ph.2 r V
  refine trace_caps (hi:=hi) tr tx (fun x hx => Int.le_trans (Int.natCast_nonneg r) hx.1.1.2)
    (cap.mono (fun _ hx => hx.1)) ?_
  intro x hx
  have := jump G pg tr.period x
  have high := top (shift x w) (by have := hx.2; rw [projection_shift]; omega)
  rw [shifted] at high
  have := dom x
  have := hx.1.2
  omega

#print axioms strict_jump
#print axioms Rim.jump_caps

end Arena.Point
