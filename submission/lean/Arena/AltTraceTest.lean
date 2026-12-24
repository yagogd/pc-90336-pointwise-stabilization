import Arena.AltTraceGenerate
import Arena.AltTraceMatch

/-! Any actual breach passes each of the prescribed finite trace
windows. Only the cylindrical gradient bound is used for this direction. -/
namespace Arena.Alt.Trace
open Arena.Point Arena.Slope Arena.Finite

def matchTest (f : Face) (b : Field) (d B : Nat) (ns V : List Site)
    (P Q D A : Nat) (rs : Rays) (H : Signed) (base bits : Region) : Bool :=
  f.windowMatch b d B (period P Q rs)
    (maskTrace ns V P Q D A rs H base f.T)
    (maskTrace ns V P Q D A rs H bits f.T)

variable {ns V : List Site} {rs : Rays} {P Q D A L k d B : Nat}
    {base bits : Region} {X Y : Site} {r : Site × Site}
    {H F U a h G F' U' : Signed} {b : Field} {f : Face}

theorem matched (pk : 0 < k) (det : determinant X Y ≠ 0) (orth : projection Y X = 0)
    (up : Along F F' (times k X)) (down : Along U U' (times k X))
    (hG : OnBands h G X Y) (cg : Cyl X G)
    (eq : Exterior (fun x => U x = max (F x) (h x))) :
    ∀ x, U' x = max (F' x) (G x) := by
  have large := hG.along (k:=k) (cg.multiple k) pk det orth
  have far' (x : Site) : ∃ T : Nat, ∀ j ≥ T, U (shift x (times j (times k X))) =
      max (F (shift x (times j (times k X)))) (h (shift x (times j (times k X)))) := by
    obtain ⟨R,hr⟩ := eq
    have pos : 0 < projection X (times k X) := by
      rw [show projection X (times k X) = _ from projection_sc X _ _]
      exact Int.mul_pos (by omega) (self_pos (det_nz det))
    obtain ⟨T,ht⟩ := far pos x ((radius X*R : Nat)+1)
    refine ⟨T,fun j hj => hr _ ?_⟩
    apply Nat.lt_of_not_ge
    intro low
    have aux := Nat.le_trans (dot_radius X _) (Nat.mul_le_mul_left _ low)
    have high := ht j hj
    change (projection X _).natAbs ≤ _ at aux
    omega
  intro x
  obtain ⟨i,hi⟩ := up x
  obtain ⟨j,hj⟩ := down x
  obtain ⟨l,hl⟩ := large x
  obtain ⟨m,hm⟩ := far' x
  let z := i+j+l+m
  rw [← hj z (by unfold z; omega),hm z (by unfold z; omega),
    hi z (by unfold z; omega),hl z (by unfold z; omega)]

theorem matchTest_of_breach (hp : 0 < P) (hq : 0 < Q) (s : ShapeData ns V P Q D L H)
    (u : Uniform ns P Q D base) (v : Profile ns P Q D A rs bits)
    (nonneg : ∀ x, 0 ≤ H x) (tails : Tails b a h)
    (eq : Exterior (fun x => marked H bits x = max (marked H base x) (h x)))
    (per : Axial b f.p f.q) (stable : Stable b) (grad : CylGradient b f.T d)
    (spec : RaySpec b a V f.T Y) (B : Nat) :
    matchTest f b d B ns V P Q D A rs H base bits = true := by
  obtain ⟨p,c,det,orth,zero⟩ := spec
  obtain ⟨G,phys,cy,ag⟩ := tails f.T Y p c det orth
  have pos := period_pos hp hq rs
  have up := sample_along pos (s.mark hp hq (profile_base hp hq u A rs)) zero
  have down := sample_along pos (s.mark hp hq v) zero
  have test := matched pos det orth up down ag cy eq
  exact Face.windowMatch_cyl per stable grad (sample_nonnegative nonneg ns V P Q D A rs base _)
    _ phys cy (fun x _ => test x)

theorem matchTest_extract (hp : 0 < P) (hq : 0 < Q) (s : ShapeData ns V P Q D L H)
    (u : Uniform ns P Q D base) (v : Profile ns P Q D A rs bits)
    (per : Axial b f.p f.q) (zero : Null V f.T)
    (yes : matchTest f b d B ns V P Q D A rs H base bits = true) :
    ∃ G, Physical b G ∧ Cyl f.T G ∧ f.Window B
      (maskTrace ns V P Q D A rs H base f.T)
      (maskTrace ns V P Q D A rs H bits f.T) G :=
  Face.windowMatch_sound per (period_pos hp hq rs)
    (maskTrace_cyl hp hq s (profile_base hp hq u A rs) zero)
    (maskTrace_cyl hp hq s v zero) yes

#print axioms matchTest_of_breach
end Arena.Alt.Trace
