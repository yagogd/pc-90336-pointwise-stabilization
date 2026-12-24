import Arena.TiltColor
import Arena.TiltWall

/-! Lift a displacement functional from the projected components of
equal color. All choices of a lift give the same value of the
functional. This construction needs no finiteness of the components. -/
namespace Arena.Slope

def orbit (p q : Nat) (F : Signed) (k : Int) (x z : Site) :=
  ∃ i, Mono F k x (moveBy p q i z)

variable {p q : Nat} {s t x y z v w i j : Site} {F H : Signed} {l : Template} {k d : Int}

theorem orbit_ne (p q : Nat) (F : Signed) (k : Int) (x : Site) :
    ∃ z, orbit p q F k x z := ⟨x,O,by rw [move_zero]; exact .base _⟩

noncomputable def orbitBase (p q : Nat) (F : Signed) (k : Int) (x : Site) :=
  Classical.choose (orbit_ne p q F k x)

theorem orbitBase_mem (p q : Nat) (F : Signed) (k : Int) (x : Site) :
    orbit p q F k x (orbitBase p q F k x) := Classical.choose_spec (orbit_ne p q F k x)

theorem orbitBase_eq (h : orbit p q F k x = orbit p q F k y) :
    orbitBase p q F k x = orbitBase p q F k y := by
  unfold orbitBase
  exact congrArg (fun P : {P : Site → Prop // ∃ a, P a} => Classical.choose P.property)
    (show (⟨orbit p q F k x,orbit_ne p q F k x⟩ : {P : Site → Prop // ∃ a, P a}) =
      ⟨orbit p q F k y,orbit_ne p q F k y⟩ from Subtype.ext h)

theorem Mono.orbit (a : Mono F k x y) (p q : Nat) :
    orbitBase p q F k x = orbitBase p q F k y := by
  apply orbitBase_eq
  funext z; apply propext
  constructor
  · rintro ⟨i,u⟩; exact ⟨i,a.symm.trans u⟩
  · rintro ⟨i,u⟩; exact ⟨i,a.trans u⟩

theorem orbitBase_move (af : Affine p q v F) (x i : Site) :
    orbitBase p q F k (moveBy p q i x) = orbitBase p q F k x := by
  apply orbitBase_eq
  funext z; apply propext
  constructor
  · rintro ⟨j,u⟩
    have m := u.move af (vec i O)
    rw [← move_sum,plus_vec,move_zero,← move_sum] at m
    exact ⟨_,m⟩
  · rintro ⟨j,u⟩
    exact ⟨shift j i,by rw [move_sum]; exact u.move af i⟩

noncomputable def orbitIndex (p q : Nat) (F : Signed) (k : Int) (x : Site) :=
  Classical.choose (orbitBase_mem p q F k x)

theorem orbitIndex_mem (p q : Nat) (F : Signed) (k : Int) (x : Site) :
    Mono F k x (moveBy p q (orbitIndex p q F k x) (orbitBase p q F k x)) :=
  Classical.choose_spec (orbitBase_mem p q F k x)

theorem index_unique (zero : ∀ i, Winding p q F k i → dot w i = 0)
    (a : Mono F k x (moveBy p q i z)) (c : Mono F k x (moveBy p q j z)) :
    dot w i = dot w j := by
  have v : Winding p q F k (vec i j) :=
    ⟨moveBy p q i z,by rw [← move_sum,plus_vec]; exact a.symm.trans c⟩
  have := zero _ v
  rw [dot_vec] at this; omega

theorem orbitLift (af : Affine p q v F) (zero : ∀ i, Winding p q F k i → dot w i = 0) :
    ∃ H, Affine p q w H ∧ ∀ x y, Mono F k x y → H x = H y := by
  let I := orbitIndex p q F k
  refine ⟨fun x => dot w (I x),?_,?_⟩
  · intro x i
    dsimp only
    rw [← dot_shift]
    have h := orbitIndex_mem p q F k (moveBy p q i x)
    rw [orbitBase_move af] at h
    apply index_unique zero h
    rw [move_sum]
    exact (orbitIndex_mem p q F k x).move af i
  · intro x y a
    have h := orbitIndex_mem p q F k x
    rw [a.orbit p q] at h
    exact index_unique zero h (a.trans (orbitIndex_mem p q F k y))

theorem Tight.color (a : Tight l k F x y) : Mono F k x y := by
  have h : F y = F x + l x y * k := by
    have h := a.2; rw [Int.mul_comm] at h; omega
  exact Point.Reach.step (Point.Reach.base rfl) a.1 (by
    unfold Color; rw [h,Int.add_mul_emod_self_right])

theorem tangent_or_integral (af : Affine p q v F) (hp : 0 < p) (hq : 0 < q)
    (hk : 0 < k) (l : Template) :
    (∃ w, v = times k w) ∨ ∃ w H, w ≠ O ∧ Affine p q w H ∧ FixedOn l k F H := by
  by_cases a : ∃ w, v = times k w
  · exact .inl a
  obtain ⟨w,nw,hw⟩ := Winding.orthogonal af hp hq hk a
  obtain ⟨H,ah,ch⟩ := orbitLift af hw
  exact .inr ⟨w,H,nw,ah,fun x y e => ch x y e.color⟩

end Arena.Slope
