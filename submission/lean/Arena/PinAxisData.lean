import Arena.PinTrue

/-! Classify the checks for each incident face. If a double test
succeeds on a zero-cost edge it supplies the strictly positive jump
needed by the tangent case, not merely a weak cylinder inequality. -/
namespace Arena.Pinned
open Arena.Point Arena.Slope

def Ordinary (c : Field) (f : Signed) (X Y : Site) (dx : Bool) : Prop :=
  (dx = true ∧ Coercive (Cone X Y) f X) ∨
    (dx = false ∧ Coercive (Cone X Y) f Y ∧ ¬ FullFront c Y)

def AxisData (b c : Field) (p q : Nat) (v : Site) (f : Signed) (X Y : Site)
    (dx : Bool) : Prop :=
  Ordinary c f X Y dx ∨
  (Coercive (Cone X Y) f Y ∧ ∃ d, JumpProof b p q v Y X d)

variable {b c a : Field} {xs : List (Site × Nat)} {H g h : Signed}
  {p q D J d N R B : Nat} {X Y z v u : Site} {i j M L m : Int}
  {V : List Site} {f f' : Face} {dx dy hi : Bool}

theorem Ordinary.side (h : Ordinary c g X Y dx) :
    Coercive (Cone X Y) g X ∨ ¬FullFront c Y :=
  h.imp (fun a => a.2) (fun a => a.2.2)

theorem Ordinary.way (x : Ordinary c g X Y dx) (y : Ordinary c g Y X dy)
    (block : ¬ReverseOffer c p q X Y dx) :
    Way c p q g X Y 0 := by
  rcases x with ⟨rfl,cost⟩|⟨rfl,cost,no⟩
  · have := y.side
    rw [cone_swap] at this
    exact .inr (.inl ⟨cost,block,this⟩)
  · exact .inr (.inr ⟨cost,no,block⟩)

theorem strict_pos (r : f.Rates b D)
    (strict : if hi then r.right < r.den*f.hi else r.den*f.lo < r.left) :
    if hi then 0 < f.hi else f.lo < 0 := by
  cases hi
  · change f.lo < 0
    apply Int.lt_of_not_ge
    intro n
    have := Int.mul_nonneg (Int.le_of_lt r.den_pos) n
    have := r.c₀
    have : r.den*f.lo < r.left := strict
    omega
  · change 0 < f.hi
    apply Int.lt_of_not_ge
    intro n
    have := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt r.den_pos) n
    have := r.c₁
    have : r.right < r.den*f.hi := strict
    omega

theorem axis_data (per : Axial b f.p f.q) (grad : GradientBound b D)
    (vert : Vertex V f f' v hi) (af : Affine f.p f.q v g)
    (ok : Alt.axisOK b f hi dx = true) (simple : dx = false → ¬FullFront c (faceAxis f hi)) :
    AxisData b c f.p f.q v g (faceAxis f' (!hi)) (faceAxis f hi) dx := by
  cases dx
  · obtain ⟨hm,pos⟩ := (Alt.axisOK_simple ..).mp ok
    exact .inl (.inr ⟨rfl,vert.rim.simple_coercive af hm pos _,simple rfl⟩)
  rw [Alt.axisOK_double] at ok
  rcases Alt.Face.doubleTest_sound D per ok with pos|⟨hm,r,strict⟩
  · exact .inl (.inl ⟨rfl,vert.coercive af pos⟩)
  have pos := strict_pos r strict
  exact .inr ⟨vert.rim.simple_coercive af hm pos _,
    jump_proof vert.first vert.rim per grad hm pos vert.tangent r strict⟩

theorem premise_swap (pre : CornerPremise b g X Y D) : CornerPremise b g Y X D := by
  obtain ⟨det,low,c,p,q,ph,pol⟩ := pre
  refine ⟨det_swap det,by rw [cone_swap]; exact low,c,p,q,ph,?_⟩
  rcases pol with pol|⟨u,dx,dy,ne,nx,ny,a,x,y,sx,sy⟩
  · exact .inl pol.symm
  · rw [cone_swap] at sx sy
    exact .inr ⟨u,dy,dx,ne,ny,nx,a,y,x,sy,sx⟩

theorem boundary_pos (fixed : Fixed H g m X Y)
    (env : Finite.PinnedEnvelope b (Finite.sources xs) a H)
    (hd : GradientBound b D) (sf : SlopeBound g J) (pre : CornerPremise b g X Y D)
    (ph : PhaseData b c p q g) (ordinary : Ordinary c g X Y dx)
    (inside : Inside H g m X Y i j) (lower : ∃ z, ∀ x, z ≤ H x - g x) :
    ∃ T : Int, ∀ x, T ≤ projection X x → m ≤ H x - g x := by
  rcases ordinary.side with cost|no
  · exact fixed.across_positive env hd sf pre cost inside lower
  · exact fixed.across env hd sf pre ph no inside lower

theorem boundary_both (fixed : Fixed H g m X Y)
    (env : Finite.PinnedEnvelope b (Finite.sources xs) a H)
    (hd : GradientBound b D) (sf : SlopeBound g J) (pre : CornerPremise b g X Y D)
    (ph : PhaseData b c p q g) (x : Ordinary c g X Y dx) (y : Ordinary c g Y X dy)
    (inside : Inside H g m X Y i j) (lower : ∃ z, ∀ x, z ≤ H x - g x) :
    ∃ T : Nat, ∀ z, T < radius z → g z + m ≤ H z := by
  obtain ⟨A,hA⟩ := boundary_pos fixed env hd sf pre ph x inside lower
  obtain ⟨B,hB⟩ := boundary_pos fixed.swap env hd sf (premise_swap pre) ph y inside.swap lower
  let K := i.natAbs+j.natAbs+A.natAbs+B.natAbs
  refine ⟨(radius X+radius Y)*K,fun z hz => Int.le_of_not_gt (fun e => ?_)⟩
  have sm : projection X z < A := Int.lt_of_not_ge (fun h => by have := hA z h; omega)
  have sm' : projection Y z < B := Int.lt_of_not_ge (fun h => by have := hB z h; omega)
  have := inside z (by omega)
  apply Nat.not_le_of_lt hz
  apply NearBox.radius_bound pre.1
  unfold NearBox K
  omega

#print axioms axis_data
#print axioms boundary_both
end Arena.Pinned
