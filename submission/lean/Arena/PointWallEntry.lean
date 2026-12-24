import Arena.PointWallArms
import Arena.PinDeficit

/-! Entrance conditions used for an activated tangent sector. In these
coordinates the positive cost is X. The physical heights on the zero
ray are controlled by a jump on a cylinder. -/
namespace Arena.Pinned

open Arena.Slope Arena.Point

structure WallData (H f : Signed) (m : Int) (X Y : Site) (i j M L : Int) (R d : Nat) : Prop where
  inside : Inside H f (m+1) X Y i j
  flat : ∀ x, Cone X Y R x → H x = f x + m
  drain : ∀ x, H x < f x + m → BoxReach (fun w => H w < f w + m) X Y M x
  spill : Spills H f m X Y i (M+radius Y+1) L
  across : Crosses H f m Y X j (M+radius X) L
  big : (R:Int)+d ≤ M
  tall : M+radius X+radius Y+1 ≤ L

variable {b c a : Field} {H h f : Signed} {P Q : Site → Prop}
  {X Y z : Site} {i j M A m K L : Int} {p q D J d R : Nat} {dx dy : Bool}

theorem WallData.raised (data : WallData H f m X Y i j M L R d)
    (phase : PhaseData b c p q f) (det : determinant X Y ≠ 0)
    (block : ¬ReverseOffer c p q X Y dx) (back : ¬ReverseOffer c p q Y X dy)
    (simple : dy = false → ¬FullFront c X)
    (cost : Coercive (Cone X Y) f X) (jump : JumpCaps b f Y X d)
    (sf : SlopeBound f J) (hH : Good b H) (hh : Physical b h)
    (le : ∀ x, h x ≤ H x+1) (hit : h z - f z = m+1)
    (high : L + armBudget p q Y + armBudget p q X ≤ depth X Y z) :
    Raised H h f m X Y i j M (Added H h f m X Y M) := by
  have large := data.big
  have tall := data.tall
  have cap := upper_cap cost hh.2 data.flat
    (A:=M+radius Y+1) (by omega) i
  have left := bar_arm phase block hH hh.1 le data.spill (by omega) hit
    (by unfold depth at high; omega) cap
  let Q := Point.Contact (Cone Y X) f h R (m+1)
  have cone : Ceiling (Cone Y X) f h R (m+1) := by
    intro x hx
    have := data.flat x (And.symm hx)
    have := le x
    omega
  have ax : Point.Axis c Q Y X dy ((R:Int)+d) := by
    refine ⟨fun _ => jump h hh _ _ cone,fun s => ⟨?_,simple s⟩⟩
    rw [cone_swap] at cost
    exact cost.contacts (cone_nested _ _) hh.2 _ _
  rw [cone_swap] at cost
  have right := pull_competitor phase (det_swap det) sf cost back ax (L:=L) (by omega)
    (fun x hx hy eq => ⟨⟨by omega,by omega⟩,eq⟩) hh le hit
    (by unfold depth at high; omega) (by omega) data.across.no_trap
  apply Wall.raised _ det data.inside data.drain le
  exact ⟨z,right,left.imp_right (fun k => ⟨cap,k⟩)⟩

theorem WallData.contact (data : WallData H f m X Y i j M L R d)
    (hit : H z < h z) (le : ∀ x, h x ≤ H x +1) (large : M ≤ depth X Y z) :
    h z - f z = m+1 := by
  have := data.big
  have := le z
  have := data.flat z (by unfold Cone; unfold depth at large; omega)
  omega

#print axioms WallData.raised

end Arena.Pinned
