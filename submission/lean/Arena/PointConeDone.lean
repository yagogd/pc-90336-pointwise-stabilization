import Arena.PointConeGrowth
import Arena.TiltMax

/-! Exact finite escape certificate from arbitrarily deep activation.
The presence of the polar vector is used only for completeness. -/
namespace Arena.Point

open Arena.Slope

variable {b : Field} {c : Signed} {A B T : Site → Prop} {x y z v u X Y W : Site}
    {r M L R : Int} {p q : Nat}

theorem ConeFire.closed (hx : Fire (coneTable c X Y r) (ConeFire c A X Y r) x) :
    ConeFire c A X Y r x := by
  let T (z : Site) := ¬ ConeFire c A X Y r z
  have cap (z : Site) (hz : T z) (_ : True) : SQuota (coneTable c X Y r) T z := by
    by_cases inside : r < projection X z ∧ r < projection Y z
    · have h : ¬ Fire c A z := fun e => hz ⟨e,inside⟩
      rw [SQuota,coneTable,ite_eq_left inside]
      exact (Grow.out h trivial).mono (fun _ _ no hit => no hit.1)
    have bound (y : Site) : off T y ≤ 1 := by unfold off; split <;> omega
    have := bound (E z)
    have := bound (W z)
    have := bound (N z)
    have := bound (S z)
    rw [SQuota,coneTable,ite_eq_right inside]
    unfold incoming
    omega
  exact Classical.byContradiction (hx T (fun _ h => h) cap)

theorem coneShot_of_deep (hp : 0 < p) (hq : 0 < q) (per : Axial b p q) (hb : Stable b)
    (_det : determinant X Y ≠ 0)
    (match' : ∀ z, r < projection X z → r < projection Y z → c z = b z)
    (pol : Polar b u) (pos : 0 < projection X u) (ny : 0 ≤ projection Y u)
    (base : ∀ x, A x → projection X x ≤ R ∨ projection Y x ≤ R)
    (deep : DeepFire c A X Y) : ∃ M, ConeShot c A X Y r M := by
  have growth := cone_tubes hp hq per hb match' pol pos ny base deep
  let v := times ((p:Int)*q) u
  have rise : 0 < projection X v := by
    unfold v
    rw [projection_times]
    exact Int.mul_pos (Int.mul_pos (by omega) (by omega)) pos
  have nondec : 0 ≤ projection Y v := by
    unfold v
    rw [projection_times]
    exact Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) ny
  have null : projection (perp u) v = 0 := by
    unfold v
    rw [projection_times,projection_perp,Int.mul_zero]
  have equal (x : Site) : b (shift x v) = b x := by
    have e : shift x v = moveBy p q (q*u.1,p*u.2) x := by
      simp only [shift,v,times,moveBy,Prod.ext_iff]; grind
    rw [e]
    exact per x (q*u.1) (p*u.2)
  have pay (x : Site) (_ : r ≤ projection X x) : coneTable c X Y r x ≤ 3 := by
    unfold coneTable
    split
    next hx => rw [match' x hx.1 hx.2]; have := hb x; omega
    next => omega
  have period (x : Site) (_ : r ≤ projection X x) :
      coneTable c X Y r x ≤ coneTable c X Y r (shift x v) := by
    unfold coneTable
    split
    next hx =>
      have high : r < projection X (shift x v) ∧ r < projection Y (shift x v) := by
        rw [projection_shift,projection_shift]; omega
      rw [ite_eq_left high,match' x hx.1 hx.2,match' _ high.1 high.2,equal]
      exact Int.le_refl _
    next =>
      split
      next hy => rw [match' _ hy.1 hy.2]; omega
      next => omega
  obtain ⟨j,w,P,pump⟩ := growth.shoots (by rw [perp_det]; omega) pay rise null period
  let Q (x : Site) (k : Nat) := projection X x ≤ (k:Int) ∧ projection Y x ≤ (k:Int)
  obtain ⟨M,ok⟩ := finite_sync Q (fun x => ⟨(projection X x).natAbs + (projection Y x).natAbs,
    fun k hk => by unfold Q; omega⟩) P
  refine ⟨M,P,w,j,?_,pump.rise,pump.period,fun _ e => .seed e,pump.step,pump.nonempty⟩
  intro x hx
  obtain ⟨fire,fx,fy⟩ := ConeFire.closed (pump.start x hx)
  obtain ⟨lx,ly⟩ := ok M (Nat.le_refl _) x hx
  exact ⟨fire,fx,lx,fy,ly⟩

theorem coneShot_either (hp : 0 < p) (hq : 0 < q) (per : Axial b p q) (hb : Stable b)
    (det : determinant X Y ≠ 0)
    (match' : ∀ z, r < projection X z → r < projection Y z → c z = b z)
    (pol : Polar b u) (ne : u ≠ O) (nx : 0 ≤ projection X u) (ny : 0 ≤ projection Y u)
    (base : ∀ x, A x → projection X x ≤ R ∨ projection Y x ≤ R)
    (deep : DeepFire c A X Y) : ∃ M, ConeShot c A X Y r M ∨ ConeShot c A Y X r M := by
  rcases directed_positive det ne nx ny with hx|hy
  · obtain ⟨M,h⟩ := coneShot_of_deep hp hq per hb det match' pol hx ny base deep
    exact ⟨M,.inl h⟩
  · obtain ⟨M,h⟩ := coneShot_of_deep hp hq per hb (det_swap det)
      (fun z hz hw => match' z hw hz) pol hy nx (fun z hz => (base z hz).symm)
      (fun L => by obtain ⟨z,gz,xz,yz⟩ := deep L; exact ⟨z,gz,yz,xz⟩)
    exact ⟨M,.inr h⟩

#print axioms coneShot_either

end Arena.Point
