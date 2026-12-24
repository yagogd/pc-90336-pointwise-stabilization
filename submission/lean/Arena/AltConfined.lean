import Arena.AltPotential

/-! A confined ray via integer credits and adaptive blocks. We formulate
the conclusion by closure of an arbitrary predicate on labelled lifts.
It may remember reachability or the legal prefix that reached a state. -/
namespace Arena.Alt
variable {I E : Type} {g : Game I E} {d : I → E → Site}
    {R U L : I → E → Prop} {A : I → Prop} {C B D M : Nat}
    {i j : I} {w z : Site} {n : Nat} {H K cap : Int}
    {P : I → Site → Prop}

def Room (B : Nat) (z : Site) : Prop :=
  -(B:Int) ≤ z.1 ∧ -(B:Int) ≤ z.2 ∧ z.2 ≤ B

def Game.Closed (g : Game I E) (d : I → E → Site) (B : Nat) (P : I → Site → Prop) : Prop :=
  ∀ i z, P i z → Room B z → g.good i (fun e => P (g.next i e) (shift z (d i e)))

theorem Game.Response.walk (resp : g.Response A R) (hC : ∀ i e, radius (d i e) ≤ C)
    (closed : g.Closed d B P)
    (ha : A i) (hp : P i z) (room : ∀ w, radius w ≤ n*C → Room B (shift z w)) :
    ∃ j w, g.Walk d R i j n w ∧ A j ∧ P j (shift z w) := by
  induction n generalizing i z with
  | zero => exact ⟨i,O,.nil _,ha,by rw [shift_O]; exact hp⟩
  | succ n ih =>
    have rz := room O (by simp [radius,O])
    rw [shift_O] at rz
    obtain ⟨e,he,hj,legal⟩ := resp i ha _ (closed i z hp rz)
    have rest (w : Site) (hw : radius w ≤ n*C) :
        Room B (shift (shift z (d i e)) w) := by
      rw [shift_assoc]
      apply room
      have := radius_add (d i e) w
      have := hC i e
      rw [Nat.succ_mul]
      omega
    obtain ⟨j,w,path,hj',next⟩ := ih hj he rest
    rw [shift_assoc] at next
    exact ⟨j,_,.cons e legal path,hj',next⟩

/-- Two strategy-specific margins at the ends. The guard is preserved by
concatenation throughout every excursion, not reset at block boundaries. -/
def Game.Guard (g : Game I E) (d : I → E → Site) (U L : I → E → Prop)
    (cap : Int) (i : I) (y : Int) : Prop :=
  (∀ {j n w}, g.Walk d U i j n w → y + w.2 ≤ cap) ∧
  (∀ {j n w}, g.Walk d L i j n w → -cap ≤ y + w.2)

theorem Game.Guard.here {y : Int} (h : g.Guard d U L cap i y) :
    -cap ≤ y ∧ y ≤ cap := by
  have a := h.1 (.nil i)
  have b := h.2 (.nil i)
  simp only [O] at a b
  omega

private theorem nextStrategy (hC : ∀ i e, radius (d i e) ≤ C)
    (can : ∀ q : Site, 0 < q.1 → ∃ R, g.Response A R ∧ g.Positive d q R)
    (hD : 2*(↑(g.states.length * C) : Int) < D) (big : (↑(g.states.length*C):Int) < M)
    (hK : 0 < K) (hH : 0 ≤ H) (hs : 2*H = K*M)
    (ru : g.Response A U) (rl : g.Response A L)
    (pu : g.Positive d (1,-(M:Int)) U) (pl : g.Positive d (1,(M:Int)) L)
    (size : H + ↑(n*C) + ↑(g.states.length*C) ≤ cap)
    (guard : g.Guard d U L cap i z.2) :
    ∃ R, g.Response A R ∧ g.Enough d R D K (tilt H z) ∧
      ∀ {j w}, g.Walk d R i j n w → g.Guard d U L cap j (z.2 + w.2) := by
  have low {j w R} (h : -H ≤ z.2) (path : g.Walk d R i j n w)
      {k m v} (p : g.Walk d L j k m v) : -cap ≤ z.2 + w.2 + v.2 := by
    have := p.lower hC big pl
    have hw := path.radius hC
    unfold radius at hw
    omega
  have high {j w R} (h : z.2 ≤ H) (path : g.Walk d R i j n w)
      {k m v} (p : g.Walk d U j k m v) : z.2 + w.2 + v.2 ≤ cap := by
    have := p.upper hC big pu
    have hw := path.radius hC
    unfold radius at hw
    omega
  by_cases up : H ≤ z.2
  · have eq : tilt H z = K * -(M:Int) := by
      unfold tilt clip
      rw [Int.mul_neg]
      omega
    rw [eq]
    refine ⟨U, ru, pu.enough (by omega) hK, ?_⟩
    intro j w path
    refine ⟨?_,fun p => low (by omega) path p⟩
    intro k m v p
    have := guard.1 (path.append p)
    simp only [shift] at this
    omega
  by_cases down : z.2 ≤ -H
  · have eq : tilt H z = K * M := by
      unfold tilt clip
      omega
    rw [eq]
    refine ⟨L, rl, pl.enough (by omega) hK, ?_⟩
    intro j w path
    refine ⟨fun p => high (by omega) path p,?_⟩
    intro k m v p
    have := guard.2 (path.append p)
    simp only [shift] at this
    omega
  obtain ⟨R,hr,en⟩ := Game.uniform_slope hC can hD hK (tilt H z)
  refine ⟨R,hr,en,?_⟩
  intro j w path
  exact ⟨fun p => high (by omega) path p, fun p => low (by omega) path p⟩

private theorem highValue (hC : ∀ i e, radius (d i e) ≤ C)
    (can : ∀ q : Site, 0 < q.1 → ∃ R, g.Response A R ∧ g.Positive d q R)
    (hD : 2*(↑(g.states.length * C) : Int) < D) (big : (↑(g.states.length*C):Int) < M)
    (hK : 0 < K) (hH : 0 ≤ H) (hs : 2*H = K*M)
    (size : H + ↑(g.block C D M*C) + ↑(g.states.length*C) ≤ cap)
    (wide : cap + ↑(g.block C D M*C) ≤ (B : Int))
    (large : (D:Int) * (↑(g.block C D M*C) * ↑(g.block C D M*C)) < K)
    (closed : g.Closed d B P) (ha : A i) (hp : P i O) (t : Nat) :
    ∃ j z, P j z ∧ Room B z ∧ t ≤ value K H z := by
  obtain ⟨U,ru,pu⟩ := can (1,-(M:Int)) (by simp)
  obtain ⟨L,rl,pl⟩ := can (1,(M:Int)) (by simp)
  have guard0 : g.Guard d U L cap i O.2 := by
    constructor
    · intro j n w p
      have := p.upper hC big pu
      simp only [O]; omega
    · intro j n w p
      have := p.lower hC big pl
      simp only [O]; omega
  have loop (r : Nat) :
      ∃ j z, P j z ∧ A j ∧ g.Guard d U L cap j z.2 ∧ (r : Int) ≤ value K H z := by
    induction r with
    | zero => exact ⟨i,O,hp,ha,guard0,by rw [value_zero hH]; omega⟩
    | succ r ih =>
      obtain ⟨j,z,pz,aj,guard,hv⟩ := ih
      have pos : 0 ≤ z.1 := by
        have := value_le hH K z
        apply Int.le_of_mul_le_mul_left _ hK
        rw [Int.mul_zero]; omega
      obtain ⟨R,resp,gain,keep⟩ := nextStrategy hC can hD big hK hH hs ru rl pu pl size guard
      have room (w : Site) (hw : radius w ≤ g.block C D M * C) : Room B (shift z w) := by
        have := guard.here
        unfold radius at hw
        simp only [Room,shift]; omega
      obtain ⟨l,w,path,al,last⟩ := resp.walk hC closed aj pz room
      refine ⟨l,_,last,al,keep path,?_⟩
      have hw := path.radius hC
      unfold radius at hw
      have gt := path.blockGain hC hK (tilt_bounds hH hs z) gain
      have := value_progress hH (by omega) large (by omega) gt
      omega
  obtain ⟨j,z,pz,_,guard,hv⟩ := loop t
  refine ⟨j,z,pz,?_,hv⟩
  have := value_le hH K z
  have pos : 0 ≤ z.1 := by
    apply Int.le_of_mul_le_mul_left _ hK
    rw [Int.mul_zero]; omega
  have := guard.here
  unfold Room
  omega

def Game.Confined (g : Game I E) (d : I → E → Site) (B : Nat) (i : I) : Prop :=
  ∀ P, g.Closed d B P → P i O →
    ∀ x : Int, ∃ j z, P j z ∧ Room B z ∧ x ≤ z.1

def Game.halfWidth (g : Game I E) (C : Nat) : Nat :=
  let T := g.states.length * C
  let D := 2*T+1
  let M := T+1
  let J := g.block C D M * C
  let h := D * (J*J) + 1
  let H : Int := (h:Int)*M
  let cap : Int := H + J + T
  cap.toNat + J

theorem Game.confined_uniform (plan : g.Planar d) (absent : g.NoTotal d)
    (hC : ∀ i e, radius (d i e) ≤ C) :
    ∃ A : I → Prop, (∃ i, A i) ∧ (g.NoPartial d → ∀ i, A i) ∧
      ∀ i, A i → g.Confined d (g.halfWidth C) i := by
  obtain ⟨A,ne,all,can⟩ := Game.common_region plan absent
  let T := g.states.length * C
  let D := 2*T+1
  let M := T+1
  let J := g.block C D M * C
  let h := D * (J*J) + 1
  let K : Int := 2*(h:Int)
  let H : Int := (h:Int)*M
  let cap : Int := H + J + T
  let B := cap.toNat + J
  have hD : 2*(↑(g.states.length * C) : Int) < D := by unfold D T; omega
  have big : (↑(g.states.length*C):Int) < M := by unfold M T; omega
  have hK : 0 < K := by unfold K h; omega
  have hH : 0 ≤ H := Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have hs : 2*H = K*M := (Int.mul_assoc _ _ _).symm
  have large : (D:Int)*((J:Int)*J) < K := by
    simp only [K,h,Int.natCast_add,Int.natCast_mul,Int.natCast_one]
    have := Int.mul_nonneg (Int.natCast_nonneg D)
      (Int.mul_nonneg (Int.natCast_nonneg J) (Int.natCast_nonneg J))
    omega
  have wide : cap + J ≤ (B:Int) := by unfold B; omega
  refine ⟨A,ne,all,?_⟩
  change ∀ i, A i → g.Confined d B i
  intro i hi P closed hp x
  obtain ⟨j,z,hz,room,high⟩ := highValue hC can hD big hK hH hs
    (Int.le_refl cap) wide large closed hi hp (K*x).toNat
  refine ⟨j,z,hz,room,?_⟩
  have := value_le hH K z
  apply Int.le_of_mul_le_mul_left _ hK
  omega

theorem Game.confined (plan : g.Planar d) (absent : g.NoTotal d) :
    ∃ A : I → Prop, (∃ i, A i) ∧ (g.NoPartial d → ∀ i, A i) ∧
      ∃ B, ∀ i, A i → g.Confined d B i := by
  obtain ⟨C,hC⟩ := g.step_bound d
  obtain ⟨A,ne,all,force⟩ := Game.confined_uniform plan absent hC
  exact ⟨A,ne,all,_,force⟩

end Arena.Alt
