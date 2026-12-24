import Arena.TiltLex

/-! A total offer at one endpoint yields, just inside the face, one
outgoing perturbation and, for the double test, an incoming one with the
same primary profile. All numerators and denominators are integers. -/
namespace Arena.Slope

open Arena.Point

def NearEnd (f : Face) (v : Site) (M : Int) (hi : Bool) : Prop :=
  Along f v M ∧ f.area < M ∧ (if hi then dot v f.s = M*f.hi - f.area else dot v f.s = M*f.lo + f.area)

variable {b : Field} {p q : Nat} {s t x y v w a z i e n X Y : Site}
  {F G H g : Signed} {l : Template} {k d c M : Int} {hi dual : Bool} {f : Face}

theorem tilt_index (rim : Point.Rim f hi v) (big : f.area < M) :
    NearEnd f (shift (times M v) (fullSlope f.p f.q (neg (faceAxis f hi)))) M hi := by
  have pm := f.area_pos
  have pos : 0 < M := by omega
  have diff := Int.mul_le_mul_of_nonneg_left (show 1 ≤ f.hi-f.lo by have := f.proper; omega)
    (Int.le_of_lt pos)
  rw [Int.mul_one,Int.mul_sub] at diff
  have eq : dot (shift (times M v) (fullSlope f.p f.q (neg (faceAxis f hi)))) f.t =
      M*f.m := by
    rw [dot_sum,dot_left,rim.1,full_neg]
    exact (show M*f.m + -dot (faceAxis f hi) f.T = M*f.m by rw [faceAxis_null]; omega)
  have ss : dot (shift (times M v) (fullSlope f.p f.q (neg (faceAxis f hi)))) f.s =
      M*(Point.EndRate f hi)-f.area*orient hi := by
    rw [dot_sum,dot_left,rim.2,full_neg,faceAxis_period,f.orientation,Int.mul_one]; omega
  refine ⟨⟨pos,eq,?_,?_⟩,big,?_⟩ <;> rw [ss] <;> cases hi <;>
    simp only [Point.EndRate,orient,ite_true,Bool.false_eq_true,ite_false,Int.mul_neg,Int.mul_one] <;> omega

theorem total_tilt (rim : Point.Rim f hi v) (tx : 0 < dot X f.T)
    (ag : Affine f.p f.q v g)
    (offer : TotalOffer (res b g) f.p f.q X (faceAxis f hi) dual) :
    ∃ a M F, NearEnd f a M hi ∧ Affine f.p f.q a F ∧
      f.Perturb b F M (fun _ => True) 1 ∧
      (dual = true → f.Perturb b F M (fun _ => True) (-1)) := by
  obtain ⟨F,G,H,aF,aG,aH,first,last⟩ := offer.affine
  obtain ⟨B,hB,step⟩ := lex_step f.hp f.hq ag aF aG first
  have ex : ∃ K : Int, ∀ M : Int, K ≤ M → dual = true → NextStep b f.p f.q M g F H := by
    by_cases h : dual = true
    · obtain ⟨C,_,second⟩ := lex_step f.hp f.hq ag aF aH (last h)
      exact ⟨C,fun M hm _ => second M hm⟩
    · exact ⟨0,fun _ _ he => False.elim (h he)⟩
  obtain ⟨K,hK⟩ := ex
  let M := max B (max K (f.area+1))
  have big : f.area < M := by dsimp only [M]; omega
  have touch := tilt_index rim big
  have aff := ag.lex aF M
  refine ⟨_,_,_,touch,aff,?_,?_⟩
  · apply (step M (by dsimp only [M]; omega)).perturb aff aG touch.1.touch touch.1.pos
    rw [← physical_as_index,Int.one_mul]; exact tx
  · intro h
    apply (hK M (by dsimp only [M]; omega) h).perturb aff aH touch.1.touch touch.1.pos
    rw [full_neg,Int.neg_mul,Int.one_mul,Int.neg_neg]; exact tx

theorem block_dual {V : List Site} {D : Nat} {d : Signed}
    (u : Setting b f.p f.q D d) (plane : HasPlane V) (mem : LinkedList b f.p f.q V)
    (fa : Facet V f) (rim : Point.Rim f hi v) (tx : 0 < dot X f.T)
    (ag : Affine f.p f.q v g) : ¬TotalOffer (res b g) f.p f.q X (faceAxis f hi) true := by
  intro offer
  obtain ⟨w,M,F,⟨a,_⟩,af,out,inc⟩ := total_tilt rim tx ag offer
  have xp := fa.exposed plane mem a.pos a.touch a.lo a.hi
  exact a.no_exit u xp af out (a.incoming u xp af (inc rfl))

theorem NearEnd.positive (near : NearEnd f v M hi) (pos : if hi then 0 < f.hi else f.lo < 0)
    (big : f.area < M) : 0 < orient hi * dot v f.s := by
  have p := f.area_pos
  have eq := near.2.2
  cases hi
  · change f.lo < 0 at pos
    change dot v f.s = M*f.lo + f.area at eq
    have := Int.mul_le_mul_of_nonneg_left (show f.lo ≤ -1 by omega) (show 0 ≤ M by omega)
    simp [orient] at this ⊢; omega
  · change 0 < f.hi at pos
    change dot v f.s = M*f.hi - f.area at eq
    have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ f.hi by omega) (show 0 ≤ M by omega)
    simp [orient] at this ⊢; omega

end Arena.Slope
