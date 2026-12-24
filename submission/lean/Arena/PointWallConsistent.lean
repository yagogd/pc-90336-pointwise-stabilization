import Arena.PointWallHigh
import Arena.PointWallPattern

/-!
For each prescribed tangent the width of the band and the period of
the eventual mask are independent of the competing field. The disk
where equality starts is allowed to depend on that field.
-/
namespace Arena.Pinned

open Arena.Slope Arena.Point Arena.Alt.Trace

variable {b : Field} {H f f₀ h : Signed}
  {X Y z t : Site} {i j M L A K m : Int} {d R J p q W D : Nat} {ns : List Site}

theorem WallData.cone (data : WallData H f m X Y i j M L R d)
    (add : Raised H h f m X Y i j M (Added H h f m X Y M))
    (det : determinant X Y ≠ 0) (cost : Coercive (Cone X Y) f X)
    (jump : JumpCaps b f Y X d) (sf : SlopeBound f J) (physical : Physical b h)
    (le : ∀ x, h x ≤ H x+1) :
    Exterior (fun x => Cone X Y (R+d) x → Added H h f m X Y M x ∧ h x ≤ H x) := by
  apply (data.right_equiv add det cost jump sf physical le).imp
  intro x ok large
  have fit := data.flat x (cone_nested _ _ R (R+d) (Nat.le_add_right ..) x large)
  have yes := (ok (by unfold Cone at large; omega)).mpr fit
  exact ⟨yes,(add.exact _ yes).2⟩

theorem WallData.consistent [DecidablePred (Added H h f m X Y M)]
    (data : WallData H f m X Y i j M L R d)
    (add : Raised H h f m X Y i j M (Added H h f m X Y M))
    (det : determinant X Y ≠ 0) (hp : 0 < p) (hq : 0 < q)
    (hu : Finite.Uniform ns p q D (fun x => decide (H x ≤ f x+m)))
    (he : Finite.Uniform ns p q D (fun x => decide (H x = f x+m)))
    (per : Period b t) (cy0 : Cyl t f₀) (cy : Cyl t f)
    (dtx : determinant t X ≠ 0) (orth : projection X t = 0) (pos : 0 < projection Y t)
    (tails : Tails b f₀ h) (cost : Coercive (Cone X Y) f X)
    (jump : JumpCaps b f Y X d) (sf : SlopeBound f J) (physical : Physical b h)
    (le : ∀ x, h x ≤ H x+1) (mx : X ∈ ns) (my : Y ∈ ns)
    (si : i.natAbs < D) (sj : j.natAbs < D) (sr : R+d < D)
    (mult : (p*q)*(projection t t).natAbs ∣ W) (hw : 0 < W) :
    Consistent ns W W D (fun x => decide (Added H h f m X Y M x)) := by
  obtain ⟨Q,tail⟩ := data.tail add det hp hq hu per cy0 cy dtx orth pos tails
  obtain ⟨T,fit⟩ := tail.fit D
  obtain ⟨S,high⟩ := data.right_equiv add det cost jump sf physical le
  have div : p*q ∣ W := Nat.dvd_trans (Nat.dvd_mul_right ..) mult
  have test := he.period hw hw
    (Nat.dvd_trans (Nat.dvd_mul_right ..) div) (Nat.dvd_trans (Nat.dvd_mul_left ..) div)
  let N := S + (radius X+radius Y)*(D+T.natAbs)
  have late (x) (hx : N < radius x) (small : (projection X x).natAbs ≤ D)
      (large : j < projection Y x) : T ≤ projection Y x := by
    apply Int.le_of_not_gt; intro e
    have := NearBox.radius_bound (K:=D+T.natAbs) (x:=x) det (by unfold NearBox; omega)
    unfold N at hx; omega
  have copy (x y) (hx : N < radius x) (hy : N < radius y)
      (same : Alt.Same ns W W D x y) (a : Added H h f m X Y M x) : Added H h f m X Y M y := by
    by_cases large : (R:Int)+d ≤ projection X x
    · have also := (Finite.uniform_clip same mx
        (show ((R:Int)+d).natAbs < D by omega)).1.mp large
      apply (high y (by unfold N at hy; omega) also).mpr
      have ex : H x = f x+m := (add.exact _ a).1
      have ee := test _ _ same
      exact of_decide_eq_true (ee.symm.trans (decide_eq_true ex))
    obtain ⟨ix,jx⟩ := add.inside _ a
    have small : (projection X x).natAbs < D := by omega
    have row := Alt.clip_small (same.2.2 _ mx) small
    have jy : j < projection Y y := by
      have := (Finite.uniform_clip same my sj).2
      omega
    have qx := (fit x (by omega) (late _ hx (by omega) jx)).mp a
    have cmp := tail.agree dtx orth (Nat.mul_pos hp hq) mult
      (Alt.Congruent.of_residues hw same.1 same.2.1) row
    exact (fit y (by omega) (late _ hy (by omega) jy)).mpr (cmp.mp qx)
  refine ⟨N,fun x y hx hy same => Bool.eq_iff_iff.mpr ?_⟩
  simp only [decide_eq_true_eq]
  exact ⟨copy _ _ hx hy same,copy _ _ hy hx same.symm⟩

#print axioms WallData.cone
#print axioms WallData.consistent

end Arena.Pinned
