import Arena.PointWallMoves
import Arena.FiniteUniform

/-! A bounded path certificate is checked with a single clipped-table
quantifier. Translation preserves comparison with the starting height. -/
namespace Arena.Pinned

open Arena.Slope Arena.Point

variable {P Q : Site → Prop} {x y w v u d : Site} {n K : Nat}

theorem Route.map_near (path : Route P n x y) (d : Site)
    (bound : radius (vec u x)+n ≤ K)
    (sub : ∀ w, radius (vec u w) ≤ K → P w → Q (shift w d)) :
    Route Q n (shift x d) (shift y d) ∧ radius (vec u y) ≤ K := by
  induction path with
  | here hx => exact ⟨.here (sub _ (by omega) hx),by omega⟩
  | @step n x y z hx e _ ih =>
    have edge : Adj (vec u x) (vec u y) := by
      have ex (w) : vec u w = shift w (neg u) := by
        apply Prod.ext <;> simp only [vec,shift,neg] <;> omega
      rw [ex,ex]
      exact adj_shift e _
    obtain ⟨p,hp⟩ := ih (by have := radius_adj edge; omega)
    exact ⟨.step (sub _ (by omega) hx) (adj_shift e _) p,hp⟩

end Arena.Pinned

namespace Arena.Finite

open Arena.Pinned Arena.Slope Arena.Point Arena.Alt

def pathEnd (stop : Region) (Y : Site) (up : Bool) (x y : Site) : Bool :=
  stop y || (up && decide (projection Y x < projection Y y))

def routeAll (ns : List Site) (P Q D : Nat) (start zone stop : Region)
    (Y : Site) (up : Bool) (n : Nat) : Bool :=
  atlasAll ns P Q (D+atlasSize ns*n)
    (fun x => !start x || routeTest zone (pathEnd stop Y up) n x)

variable {start zone stop : Region} {P Q D n : Nat} {ns : List Site} {X Y x y : Site}
  {up : Bool}

theorem route_uniform (hp : 0 < P) (hq : 0 < Q)
    (hz : Uniform ns P Q D zone) (hs : Uniform ns P Q D stop)
    (Y : Site) (up : Bool) (n : Nat) :
    Uniform ns P Q (D+atlasSize ns*n) (routeTest zone (pathEnd stop Y up) n) := by
  have move (x y) (h : Same ns P Q (D+atlasSize ns*n) x y)
      (yes : routeTest zone (pathEnd stop Y up) n x = true) :
      routeTest zone (pathEnd stop Y up) n y = true := by
    let d := vec x y
    have same (z) (near : radius (vec x z) ≤ n) : Same ns P Q D z (shift z d) := by
      have e := h.translate hp hq (vec x z) (D:=D)
        (Nat.add_le_add_left (Nat.mul_le_mul_left _ near) _)
      rwa [plus_vec,show shift y (vec x z) = shift z d by
        apply Prod.ext <;> simp only [shift,vec,d] <;> omega] at e
    rw [routeTest_iff] at yes ⊢
    obtain ⟨z,path,goal⟩ := yes
    obtain ⟨r,near⟩ := path.map_near (u:=x) (K:=n) (Q:=fun z => zone z = true) d
      (by simp [vec,radius]) (fun w h e => (hz _ _ (same w h)).symm.trans e)
    have xy : shift x d = y := plus_vec x y
    rw [xy] at r
    refine ⟨_,r,?_⟩
    simp only [pathEnd,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at goal ⊢
    rw [← hs _ _ (same z near),projection_shift]
    have := projection_shift Y x d
    rw [xy] at this
    rw [show (projection Y y < projection Y z + projection Y d) = (projection Y x < projection Y z)
      from propext (by omega)]
    exact goal
  intro x y he
  exact Bool.eq_iff_iff.mpr ⟨move x y he,move y x he.symm⟩

theorem routeAll_iff (hp : 0 < P) (hq : 0 < Q) (ha : Uniform ns P Q D start)
    (hz : Uniform ns P Q D zone) (hs : Uniform ns P Q D stop)
    (Y : Site) (up : Bool) (n : Nat) :
    routeAll ns P Q D start zone stop Y up n = true ↔
      ∀ x, start x = true → Finds (fun w => zone w = true)
        (fun s t => stop t = true ∨ up = true ∧ projection Y s < projection Y t) n x := by
  have h := (ha.enlarge (List.Subset.refl _) (Nat.le_add_right D (atlasSize ns*n))).combine
    (route_uniform hp hq hz hs Y up n) (fun a b => !a || b)
  rw [routeAll,atlasAll_iff hp hq h]
  simp only [Bool.or_eq_true,Bool.not_eq_true',routeTest_iff,pathEnd,Bool.and_eq_true,
    decide_eq_true_eq]
  constructor
  · intro test x e
    exact (test x).resolve_left (by simp [e])
  · intro test x
    cases ex : start x with
    | false => exact .inl rfl
    | true => exact .inr (test x ex)

end Arena.Finite
