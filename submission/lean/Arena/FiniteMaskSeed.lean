import Arena.FiniteMaskCut

/-! The distinguished bit is retained when bounding the perturbation.
Minimize its squared distance first. A sufficiently distant bit can be
pulled back past a repeated pair of collars. No connectedness, nonempty
exterior, or disjointness of the exceptional strips is required. -/

namespace Arena.Finite.Mask

open Point Alt Slope

def horizon (ns ms : List Site) (p q D r M : Nat) :=
  atlasBound (basis ns ms) p q (depth D r) + r +
    (size ns ms + size ns ms) * (r + ceiling (size ns ms) (width ns ms r) (p*q) M)

def seedBound (ns ms : List Site) (p q D r : Nat) :=
  let H := horizon ns ms p q D r (enter ns ms D r)
  H*H

def protect (ns ms : List Site) (p q D r : Nat) :=
  enter ns ms D r + size ns ms * seedBound ns ms p q D r + 1

def bound (ns ms : List Site) (p q D r : Nat) :=
  let H := horizon ns ms p q D r (protect ns ms p q D r)
  H*H

variable {ns ms : List Site} {p q D r M : Nat} {n X x y : Site}
  {c : Signed} {A B req : Region} {T : Site → Prop}

theorem width_ge (ns ms : List Site) (r : Nat) : r ≤ width ns ms r := by
  have h := Nat.mul_le_mul_right r (atlasSize_pos (basis ns ms))
  rw [Nat.one_mul] at h
  exact Nat.le_trans h (Nat.le_add_right _ _)

theorem Data.cut_at (dat : Data ns p q D c A B) (T : Site → Prop)
    (low : enter ns ms D r ≤ M) (exc : Exceptions ms r x)
    (big : horizon ns ms p q D r M < radius x) :
    ∃ n X t k, Cut ns ms p q D r T n X t k ∧ M ≤ t ∧ Tube n X (width ns ms r) t x ∧
      ∃ y, Tube n X (width ns ms r) t y ∧ x = shift y (times k X) := by
  unfold horizon at big
  obtain ⟨n,hn,nn,near⟩ := exc.resolve_left (by omega)
  obtain ⟨X,u,dir⟩ := axis_exists (L:=size ns ms) nn (atlasSize_le (basis_right hn)) x
  have above := u.tube_large (M:=ceiling (size ns ms) (width ns ms r) (p*q) M)
    near dir (by omega)
  obtain ⟨t,k,large,pos,div,high,seam⟩ := u.match T (Nat.mul_pos dat.hp dat.hq) (width ns ms r) M
  have inc : 0 ≤ projection X (times k X) := by
    rw [show projection X (times k X) = _ from projection_sc X k X]
    exact Int.mul_nonneg (Int.natCast_nonneg _) (Int.le_of_lt (self_pos u.nx))
  have side := Nat.le_trans near (width_ge ns ms r)
  let y := vec (times k X) x
  have back : x = shift y (times k X) := by rw [shift_comm]; exact (plus_vec ..).symm
  have a := u.normal y k
  have b := projection_shift X y (times k X)
  rw [← back] at a b
  refine ⟨n,X,t,k,⟨u,by omega,pos,div,seam⟩,large,⟨side,by omega⟩,y,?_,back⟩
  exact ⟨by rwa [← a],by omega⟩

theorem Data.seed (dat : Data ns p q D c A B) (hr : Uniform ns p q D req)
    (ex : MaskRequest c A B req ms r) :
    ∃ T x, Fit c A B ms r T ∧ T x ∧ req x = true ∧ radius x ≤ seedBound ns ms p q D r := by
  let occupied (x : Site) := ∃ T, Fit c A B ms r T ∧ T x ∧ req x = true
  obtain ⟨U,z,hu,hz⟩ := request_iff.mp ex
  obtain ⟨x,⟨T,fit,tx,re⟩,least⟩ := min_at occupied energy z ⟨U,hu,hz⟩
  let H := horizon ns ms p q D r (enter ns ms D r)
  by_cases near : radius x ≤ H
  · exact ⟨T,x,fit,tx,re,Nat.le_trans (radius_energy x) (energy_le near)⟩
  have big := Nat.lt_of_not_ge near
  by_cases exc : Exceptions ms r x
  · obtain ⟨n,X,t,k,g,_,_,y,inside,back⟩ := dat.cut_at T (Nat.le_refl _) exc big
    obtain ⟨V,hv,pull,_⟩ := g.splice dat fit
    have vy : V y := (pull _ inside).mpr (by rwa [← back])
    have ry : req y = true := by rwa [g.transfer hr inside,← back]
    have small := least y ⟨V,hv,vy,ry⟩
    rw [back] at small
    exact False.elim (Nat.not_le_of_lt (g.further inside) small)
  · obtain ⟨y,small,same⟩ := representative (basis ns ms) dat.hp dat.hq (depth D r) x
    have eq := same.weaken (ms:=ns) (d:=D) basis_left (by unfold depth; omega)
    have fixed := mt (same_exceptions same (r:=r) (by unfold depth; omega)).mpr exc
    have ty : T y := (fit.fixed _ fixed).mpr (by
      rw [← dat.hb _ _ eq]; exact (fit.fixed _ exc).mp tx)
    have ry : req y = true := by rwa [← hr _ _ eq]
    have sy : radius y ≤ H := by unfold H horizon; omega
    exact ⟨T,y,fit,ty,ry,Nat.le_trans (radius_energy y) (energy_le sy)⟩

end Arena.Finite.Mask
