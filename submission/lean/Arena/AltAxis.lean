import Arena.AltAxisTrace

/-! Strict cylinder-rate gap at a zero-cost edge. One fixed backward
comparison suffices. Its length is the additive cylinder error plus one,
because the endpoint rate and all tested inequalities are integral. -/
namespace Arena.Point
open Arena.Slope

variable {f : Face} {hi : Bool} {v X : Site} {g h G : Signed}
  {b : Field} {r D : Nat} {V : Int}

theorem Rim.transverse (rim : Rim f hi v) (aff : Affine f.p f.q v g)
    (x : Site) (i : Int) : g (f.tr x i) = g x + i * EndRate f hi := by
  rw [Alt.Face.tr_move,aff,dot_times,rim.2]

theorem Rim.strict_trace (rim : Rim f hi v) (aff : Affine f.p f.q v g)
    (c : f.Rates b D) (hm : f.m = 0)
    (strict : if hi then c.right < c.den*f.hi else c.den*f.lo < c.left) :
    ∃ d : Nat, ∀ G, Physical b G → Cyl f.T G → SlopeBound G D →
      ∀ (r : Nat) (V : Int), (∀ x, (r:Int) ≤ projection (faceAxis f hi) x → G x ≤ V + g x) →
      ∀ x, (r:Int)+d ≤ projection (faceAxis f hi) x → G x < V + g x := by
  obtain ⟨B,hB⟩ := c.bound hm
  let j := (B:Int)+1
  have hj : 0 ≤ j := by unfold j; omega
  have large : (B:Int) < j := by unfold j; omega
  refine ⟨(j*dot (faceAxis f hi) f.S').natAbs,?_⟩
  intro G ph cy sl r V top x deep
  apply Int.lt_of_not_ge
  intro bad
  have prev (i : Int) (hi' : i=j ∨ i= -j) : G (f.tr x i) - G x ≤ i*EndRate f hi := by
    have reach : (r:Int) ≤ projection (faceAxis f hi) (f.tr x i) := by
      change (r:Int) + _ ≤ dot (faceAxis f hi) x at deep
      change (r:Int) ≤ dot (faceAxis f hi) (shift x (times i f.S'))
      rw [dot_shift,dot_times]
      rcases hi' with rfl|e
      · omega
      rw [e,Int.neg_mul]
      omega
    have := top (f.tr x i) reach
    rw [rim.transverse aff] at this
    omega
  have rates := hB G ph cy sl
  cases hi
  · have s : c.den*f.lo < c.left := strict
    have cmp := Int.mul_le_mul_of_nonneg_right (show c.den*f.lo+1 ≤ c.left by omega) hj
    rw [Int.add_mul,Int.one_mul] at cmp
    have d := Int.mul_le_mul_of_nonneg_left (prev j (Or.inl rfl)) (Int.le_of_lt c.den_pos)
    change c.den*(G (shift x (times j f.S'))-G x) ≤ c.den*(j*f.lo) at d
    rw [Int.mul_comm j f.lo,←Int.mul_assoc] at d
    have := (rates x j hj).1
    omega
  · have s : c.right < c.den*f.hi := strict
    have cmp := Int.mul_le_mul_of_nonneg_right (show c.right+1 ≤ c.den*f.hi by omega) hj
    rw [Int.add_mul,Int.one_mul] at cmp
    have d := prev (-j) (Or.inr rfl)
    change G (f.tr x (-j))-G x ≤ -j*f.hi at d
    rw [Int.neg_mul] at d
    have u := Int.mul_le_mul_of_nonneg_left
      (show j*f.hi ≤ G x-G (f.tr x (-j)) by omega) (Int.le_of_lt c.den_pos)
    rw [Int.mul_comm j f.hi,←Int.mul_assoc] at u
    have e : shift (f.tr x (-j)) (times j f.S') = x := by
      change f.tr (f.tr x (-j)) j = x
      rw [Alt.Face.tr_tr,show -j+j = 0 by omega,Alt.Face.tr_zero]
    have := (rates (f.tr x (-j)) j hj).2
    rw [e] at this
    omega

theorem Rim.gap (rim : Rim f hi v) (aff : Affine f.p f.q v g)
    (per : Axial b f.p f.q) (stable : Stable b) (c : f.Rates b D) (hm : f.m = 0)
    (strict : if hi then c.right < c.den*f.hi else c.den*f.lo < c.left)
    (tx : 0 < dot X f.T) :
    Gap b g (Cone X (faceAxis f hi)) X (faceAxis f hi) D := by
  have pos : if hi then 0 < f.hi else f.lo < 0 := by
    cases hi
    · change f.lo < 0
      apply Int.lt_of_not_ge
      intro n
      have := Int.mul_nonneg (Int.le_of_lt c.den_pos) n
      have := c.c₀
      have : c.den*f.lo < c.left := strict
      omega
    · change 0 < f.hi
      apply Int.lt_of_not_ge
      intro n
      have := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt c.den_pos) n
      have := c.c₁
      have : c.right < c.den*f.hi := strict
      omega
  obtain ⟨d,deficit⟩ := rim.strict_trace aff c hm strict
  have cg : Cyl f.T g := by
    intro x
    have := aff x f.t
    rw [rim.1,hm,Int.add_zero] at this
    exact this
  have pt : Period b f.T := per.period f.t.1 f.t.2
  refine ⟨d,?_⟩
  intro h held sl r V ceil
  obtain ⟨u,G,tr,pg,sg,dom,top⟩ := cone_trace stable pt held.1 sl ceil
    (rim.side_lower aff hm pos) cg tx (faceAxis_null f hi)
  have cap := (rim.simple_coercive aff hm pos X).contacts (cone_nested _ _) held.1.2 r V
  refine trace_caps (hi:=hi) tr tx (fun x hx => Int.le_trans (Int.natCast_nonneg r) hx.1.1.2)
    (cap.mono (fun _ hx => hx.1)) ?_
  intro x hx
  have := deficit G pg tr.period sg r V top x hx.2
  have := dom x
  have := hx.1.2
  omega

#print axioms Rim.gap
#print axioms Vertex.coercive

end Arena.Point
