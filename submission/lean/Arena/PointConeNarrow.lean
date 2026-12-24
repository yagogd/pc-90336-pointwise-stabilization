import Arena.PointConeShot

/-!
Arbitrarily deep activation confined to a narrow strip already gives
the long finite histories needed for pumping. The polar vector may be
tangent to one side of the cone.
-/
namespace Arena.Point

open Arena.Slope

def ConeFire (c : Signed) (A : Site → Prop) (X Y : Site) (r : Int) (z : Site) :=
  Fire c A z ∧ r < projection X z ∧ r < projection Y z

def DeepFire (c : Signed) (A : Site → Prop) (X Y : Site) :=
  ∀ R : Int, ∃ z, Fire c A z ∧ R < projection X z ∧ R < projection Y z

variable {b : Field} {c : Signed} {A B T : Site → Prop} {x y z v u X Y : Site}
    {r M L R : Int} {W : Nat}

theorem perp_det (u X : Site) : determinant (perp u) X = -projection X u := by
  simp only [perp,determinant,projection]; grind

theorem cone_loss (pos : 0 < projection X u)
    (side : (projection (perp u) z - projection (perp u) x).natAbs ≤ W)
    (step : projection Y u * (projection X z - projection X x) ≤ L) :
    projection Y z - projection Y x ≤ max 0 (L + ((determinant X Y).natAbs*W : Nat)) := by
  have id : projection X u * (projection Y z - projection Y x) =
      projection Y u * (projection X z - projection X x) +
      determinant X Y * (projection (perp u) z - projection (perp u) x) := by
    simp only [projection,determinant,perp]
    grind
  have err := Nat.mul_le_mul_left (determinant X Y).natAbs side
  rw [← Int.natAbs_mul] at err
  by_cases small : projection Y z ≤ projection Y x
  · omega
  have := Int.mul_le_mul_of_nonneg_right (show 1 ≤ projection X u by omega)
    (show 0 ≤ projection Y z - projection Y x by omega)
  rw [Int.one_mul] at this
  omega

theorem cone_narrow (pos : 0 < projection X u) (ny : 0 ≤ projection Y u)
    (large : r ≤ M)
    (width : Narrow (ConeFire c A X Y M) (perp u))
    (base : ∀ x, A x → projection X x ≤ M ∨ projection Y x ≤ M)
    (deep : DeepFire c A X Y) :
    LongTubes (coneTable c X Y r) (ConeFire c A X Y r) (perp u) X r := by
  obtain ⟨W,narrow⟩ := width
  refine ⟨W,?_⟩
  intro L
  let E := max 0 (projection Y u * L + ((determinant X Y).natAbs * W : Nat))
  obtain ⟨z,gz,fz,tz⟩ := deep (max (M+radius X+L) (M+radius Y+E))
  let C := Reach (ConeFire c A X Y M) z
  let h := projection X z - L
  let B (x : Site) := C x ∧ projection X x < h
  have root : C z := .base ⟨gz,by omega,by unfold E at tz; omega⟩
  refine ⟨h,B,C,z,by unfold h; omega,?_,?_,?_,by unfold h; omega⟩
  · intro x hx
    have := hx.1.finish
    exact ⟨.seed ⟨this.1,by have := this.2.1; omega,by have := this.2.2; omega⟩,hx.2⟩
  · intro x y gx gy _ _
    have cx : C x := gx.start.elim And.left id
    have cy : C y := gy.start.elim And.left id
    exact narrow y x (cy.symm.trans cx)
  · apply Grow.trim gz root
    intro x hx _ out
    have hi : h ≤ projection X x := Int.le_of_not_gt (fun e => out ⟨hx,e⟩)
    have side : (projection (perp u) z - projection (perp u) x).natAbs ≤ W := by
      have := narrow z x hx
      have := narrow x z hx.symm
      omega
    have low : M + radius Y < projection Y x := by
      have cmp : projection Y z - projection Y x ≤ E := cone_loss pos side
        (Int.mul_le_mul_of_nonneg_left (show projection X z - projection X x ≤ L by unfold h at hi; omega) ny)
      omega
    have room : M + radius X < projection X x := by unfold h at hi; omega
    refine ⟨fun ax => by have := base x ax; omega,fun _ => ⟨hx,?_,?_⟩⟩
    · exact Int.le_of_eq (ite_eq_left (show r < projection X x ∧ r < projection Y x by omega)).symm
    · intro y e gy
      exact hx.step e ⟨gy,by have := projection_step X e.symm; omega,
        by have := projection_step Y e.symm; omega⟩

end Arena.Point
