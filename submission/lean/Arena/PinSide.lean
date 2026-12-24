import Arena.PinRoof

/-! Scale comparisons at an incident edge and on its maximizing cone.
All slopes are integral period increments. -/
namespace Arena.Pinned
open Arena.Slope Arena.Point
open Arena.Finite (support plane)

variable {b c a : Field} {xs : List (Site × Nat)} {H g h : Signed}
  {p q D R B : Nat} {f f' : Face} {X Y x y z u v w : Site} {i j A k m : Int}
  {V : List Site} {d : Signed} {hi : Bool}

theorem NearHull.rounded (near : NearHull p q V H B) (hp : 0 < p) (hq : 0 < q)
    (x : Site) : (H x - plane (lifted p q V) (p*q) x).natAbs ≤ B + p*q := by
  let t := support (lifted p q V) x
  let K := ((p*q:Nat):Int)
  have hk : 0 < K := by have := Nat.mul_pos hp hq; unfold K; omega
  have cmp : (K*H x-t).natAbs ≤ B := by
    unfold K; rw [Int.natCast_mul]; exact near x
  have hu := Int.emod_lt_of_pos t hk
  have hl := Int.emod_nonneg t (Int.ne_of_gt hk)
  have e := Int.emod_add_mul_ediv t K
  have bd : (H x - t/K).natAbs ≤ (K*(H x - t/K)).natAbs := by
    rw [Int.natAbs_mul]
    simpa using Nat.mul_le_mul_right (H x - t/K).natAbs (show 1 ≤ K.natAbs by omega)
  rw [Int.mul_sub] at bd
  change (H x-t/K).natAbs ≤ B+p*q
  have eq : K = ↑(p*q : Nat) := rfl
  omega

theorem NearHull.on_cone (near : NearHull p q V H B) (hp : 0 < p) (hq : 0 < q)
    (af : Affine p q v g) (zero : O ∈ V)
    (cone : ∀ x, Cone X Y 0 x → MaxAt V v (liftSlope p q x)) :
    ∃ k, ∀ x, Cone X Y 0 x → H x - g x ≤ k := by
  obtain ⟨L,hL⟩ := af.error hp hq
  have pos : 1 ≤ (p:Int)*q := by
    have := Int.mul_pos (show (0:Int) < p by omega) (show (0:Int) < q by omega)
    omega
  refine ⟨(B:Int)+L,fun x hx => ?_⟩
  have a := near x
  rw [lift_max zero (cone x hx)] at a
  have := hL x
  by_cases le : 0 ≤ H x - g x
  · have cmp := Int.mul_le_mul_of_nonneg_right pos le
    rw [Int.one_mul,Int.mul_sub] at cmp
    omega
  · omega

theorem NearHull.edge (near : NearHull f.p f.q V H B)
    (af : Affine f.p f.q v g) (fa : Facet V f) (rim : Point.Rim f hi v) (m : Int) :
    ∃ i : Int, ∀ x, H x - g x < m → i < projection (faceAxis f hi) x := by
  obtain ⟨w,hw,other⟩ := fa.ends (!hi)
  obtain ⟨L,hL⟩ := af.error f.hp f.hq
  let K := (B:Int)+L+(f.p:Int)*f.q*m
  refine ⟨min (-K) 0,fun x hx => ?_⟩
  have gt := Int.mul_lt_mul_of_pos_left hx
    (Int.mul_pos (show (0:Int) < f.p by have := f.hp; omega) (show (0:Int) < f.q by have := f.hq; omega))
  rw [Int.mul_sub] at gt
  have a := near x
  have le := lift_ge (p:=f.p) (q:=f.q) hw x
  have b := hL x
  have eq : dot (liftSlope f.p f.q v) x - dot (liftSlope f.p f.q w) x =
      (f.hi-f.lo)*projection (faceAxis f hi) x := by
    change _ = _ * dot (faceAxis f hi) x
    rw [lift_pairing,lift_pairing,rim.difference other,faceAxis_eval]
  by_cases pos : 0 < projection (faceAxis f hi) x
  · omega
  · have cmp := Int.mul_le_mul_of_nonneg_right
      (show 1 ≤ f.hi-f.lo by have := f.proper; omega)
      (show 0 ≤ -projection (faceAxis f hi) x by omega)
    rw [Int.one_mul,Int.mul_neg] at cmp
    unfold K
    omega

theorem vertex_rigid (env : Finite.PinnedEnvelope b (Finite.sources xs) a H)
    (u : Setting b f.p f.q D d) (mem : LinkedList b f.p f.q V)
    (pl : HasPlane V) (near : NearHull f.p f.q V H B)
    (vert : Vertex V f f' v hi) :
    ∃ g m, Affine f.p f.q v g ∧ Fixed H g m (faceAxis f' (!hi)) (faceAxis f hi) ∧
      CornerPremise b g (faceAxis f' (!hi)) (faceAxis f hi) D := by
  obtain ⟨g,af,pre⟩ := Alt.pairOK_sound D u.per u.stable vert (corner_complete u pl mem vert)
  obtain ⟨K,hK⟩ := pinned_lower env u.hp u.hq (((mem _).mp vert.mem).accessible u.stable) af
  obtain ⟨J,sf⟩ := af.slope_bound u.hp u.hq
  have outside (m : Int) :
      ∃ i j, Inside H g m (faceAxis f' (!hi)) (faceAxis f hi) i j := by
    have ng : NearHull f'.p f'.q V H B := by rw [vert.grid.1,vert.grid.2]; exact near
    have ag : Affine f'.p f'.q v g := by rw [vert.grid.1,vert.grid.2]; exact af
    obtain ⟨i,hi⟩ := ng.edge ag vert.second vert.rim' m
    obtain ⟨j,hj⟩ := near.edge af vert.first vert.rim m
    exact ⟨i,j,fun x hx => ⟨hi _ hx,hj _ hx⟩⟩
  obtain ⟨m,hm⟩ := rigid env u.grad sf pre outside ⟨_,hK⟩
    (near.on_cone u.hp u.hq af pl.1 (fun x => (vert.cone x).mp))
  exact ⟨g,m,af,hm,pre⟩

#print axioms vertex_rigid

end Arena.Pinned
