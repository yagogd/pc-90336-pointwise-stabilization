import Arena.PointRays
import Arena.AltFront

/-! A finite positive section at a translated corner forces paths to
arbitrarily far active sites in a fixed direction, by the confined game. -/
namespace Arena.Point

variable {b : Field} {P : Site → Prop} {p q : Nat} {n x y z u X Y : Site}

/-- Polar condition expressed in terms of actual full fronts. No test of
the absence of nonperiodic forts is used by this definition. -/
def Polar (b : Field) (u : Site) : Prop :=
  ∀ n : Site, 0 < projection n u → ¬ FullFront b n

def StrongPolar (b : Field) (u : Site) : Prop :=
  ∀ n : Site, 0 < projection n u → ¬ HalfFort b n

theorem Polar.strip (h : Polar b u) (hp : 0 < p) (hq : 0 < q)
    (hb : Stable b) (per : Axial b p q) (ne : u ≠ O) :
    Alt.Strip b p q (neg u) (perp u) := by
  apply Alt.strip_of_noFront hp hq hb per
  intro n hn
  apply h
  rw [Alt.opposite_dot,projection_neg,projection_perp,Int.mul_zero,Int.add_zero,
      Int.mul_neg,Int.neg_neg]
  exact Int.mul_pos hn (self_pos ne)

def SeedBox (X Y : Site) (cut top : Int) (z : Site) : Prop :=
  cut < projection X z ∧ cut < projection Y z ∧
  projection X z ≤ top ∧ projection Y z ≤ top

theorem positive_section (hp : 0 < p) (hq : 0 < q) (hb : Stable b)
    (det : determinant X Y ≠ 0) (ne : u ≠ O)
    (nx : 0 ≤ projection X u) (ny : 0 ≤ projection Y u)
    (strip : Alt.Strip b p q (neg u) (perp u)) :
    ∃ K : Nat, ∀ cut : Int, ∀ P : Site → Prop,
      (∀ z, cut < projection X z → cut < projection Y z → P z → Quota b P z) →
      (∀ z, SeedBox X Y cut (cut+K) z → ¬ P z) →
      CornerExit P X Y cut (cut+K) ∧ (0 < projection Y u → SideExit P Y (cut+K)) := by
  obtain ⟨A,B,a,per,game⟩ := strip
  let m := max (rayError u X B) (rayError u Y B)
  obtain ⟨K,placed⟩ := translated_corner det hp hq a per m
  refine ⟨K,?_⟩
  intro cut P quota seed
  obtain ⟨c,active,lx,ux,ly,uy⟩ := placed cut
  have bx : rayError u X B ≤ m := Nat.le_max_left _ _
  have by' : rayError u Y B ≤ m := Nat.le_max_right _ _
  let Q (z : Site) := cut < projection X z ∧ cut < projection Y z
  let D := SeedBox X Y cut (cut+K)
  have ex (L : Int) : ∃ t, From P Q D t ∧ (L < projection X t ∨ L < projection Y t) ∧
      (0 < projection Y u → L < projection Y t) := by
    obtain ⟨t,at',parallel,h,far,fary⟩ := forward_target det hp hq ne nx ny per active L
    have zone (z : Site) (hz : Alt.HalfStrip B (neg u) (perp u) t z)
        (small : projection (neg u) z ≤ projection (neg u) c) : Q z := by
      have := (ray_bounds ne nx parallel hz small).1
      have := (ray_bounds ne ny parallel hz small).1
      exact ⟨by omega,by omega⟩
    refine ⟨t,positive_target hb (game t at') (projection (neg u) c) h zone ?_ ?_,far,fary⟩
    · intro z hz small
      obtain ⟨a,d⟩ := zone z hz small
      exact quota z a d
    · intro z hz small close
      obtain ⟨a,d⟩ := zone z hz small
      have := (ray_bounds ne nx parallel hz small).2 close
      have := (ray_bounds ne ny parallel hz small).2 close
      have ok : D z := ⟨a,d,by omega,by omega⟩
      exact ⟨ok,seed z ok⟩
  constructor
  · intro L
    obtain ⟨t,⟨s,h,walk⟩,far,_⟩ := ex L
    exact ⟨s,t,walk,h.2.2.1,h.2.2.2,far⟩
  · intro pos L
    obtain ⟨t,⟨s,h,walk⟩,_,far⟩ := ex L
    exact ⟨s,t,walk.mono (fun _ hw => hw.1),h.2.2.2,far pos⟩

theorem polar_positive (hp : 0 < p) (hq : 0 < q) (hb : Stable b) (per : Axial b p q)
    (det : determinant X Y ≠ 0) (ne : u ≠ O)
    (nx : 0 ≤ projection X u) (ny : 0 ≤ projection Y u)
    (polar : Polar b u) :
    ∃ K : Nat, ∀ cut : Int, ∀ P : Site → Prop,
      (∀ z, cut < projection X z → cut < projection Y z → P z → Quota b P z) →
      (∀ z, SeedBox X Y cut (cut+K) z → ¬ P z) →
      CornerExit P X Y cut (cut+K) ∧ (0 < projection Y u → SideExit P Y (cut+K)) :=
  positive_section hp hq hb det ne nx ny (polar.strip hp hq hb per ne)

end Arena.Point
