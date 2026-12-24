import Arena.AltContacts
import Arena.AltBands
import Arena.AltCeil

/-! A marked contact supplies exact realisations on the cylinder, by
taking maxima of translated upper traces. -/
namespace Arena.Alt.Face.Match
open Arena.Slope

variable {f : Face} {b : Field} {D W w r : Nat} {c : f.Rates b D}
  {A : f.Columns b D W w} (M : Match c A)

private theorem read_shift (A : f.Columns b D W w) (x : Site) (t : Int) :
    A.G (shift x (times t f.S')) = A.lower x (f.Y x+t) := by
  have := f.cyl_read A.trace.period x (f.Z x) (f.Y x+t)
  rwa [point_step,point_decomp] at this

theorem shadow_bound {u : Site} (hu : ¬ M.Q u) (x z : Site)
    (wide : (f.Y z-f.Y x).natAbs ≤ w) :
    let T := times (M.level true x-f.Y x) f.S'
    M.d*(A.G (shift z T)-A.G (shift x T)) ≤ M.profile true z-M.profile true x := by
  let t := M.level true x - f.Y x
  have hm := (M.noQ hu).1
  have cmp := M.compare true true x z (f.Y z+t) (by unfold t; omega)
  have := Int.mul_le_mul_of_nonneg_left (A.lower_shadow hm z (f.Y z+t))
    (Int.le_of_lt M.den)
  rw [centre,M.marked hu x,Int.mul_add] at cmp
  have e : M.a*t = M.a*M.level true x - M.a*f.Y x := Int.mul_sub ..
  dsimp only
  rw [read_shift,read_shift,show f.Y x+(M.level true x-f.Y x) = M.level true x by omega,
    profile,profile,hm,Int.mul_zero,Int.zero_mul,Int.zero_mul,Int.mul_sub]
  unfold t at *
  omega

theorem shadow_band (per : Axial b f.p f.q) {u : Site} (hu : ¬ M.Q u) (wide : 2*r ≤ w) :
    f.BandAt b D r (fun x => ceil M.d (M.profile true x)) := by
  have hm := (M.noQ hu).1
  have cyl : Cyl f.T (fun x => ceil M.d (M.profile true x)) := by
    intro x
    have := M.affine true x f.t
    rw [M.vector_t,hm,Int.mul_zero,Int.add_zero] at this
    exact congrArg (ceil M.d) this
  apply band_of_points cyl
  intro x hx
  let T := times (M.level true x-f.Y x) f.S'
  let a := ceil M.d (M.profile true x) - A.G (shift x T)
  have pt : Period b T := period_multiple (show Period b f.S' from per.period f.s.1 f.s.2) _
  refine ⟨_,(A.gphys.move pt).plus a,?_,?_,?_,?_⟩
  · intro z
    dsimp only
    rw [shift_assoc,shift_comm f.T,← shift_assoc,A.trace.period]
  · intro z y e
    have := A.trace.slope A.slope _ _ (adj_shift e T)
    dsimp only; omega
  · unfold a; omega
  intro z hz
  have h : M.d*(A.G (shift z T)-A.G (shift x T)) ≤ M.profile true z-M.profile true x :=
    M.shadow_bound hu x z (by omega)
  have h' := ceil_step M.den h
  unfold a
  omega

def rounded (i : Bool) := rescale M.d c.den (M.profile i)

theorem rounded_band (per : Axial b f.p f.q) {u : Site} (hu : ¬ M.Q u) (wide : 2*r ≤ w) :
    f.BandAt b D r (fun x => ceil c.den (M.rounded true x)) := by
  have e : (fun x => ceil c.den (M.rounded true x)) = (fun x => ceil M.d (M.profile true x)) :=
    funext (fun _ => ceil_twice M.den c.den_pos _)
  rw [e]
  exact M.shadow_band per hu wide

theorem rounded_le (x : Site) : M.rounded true x ≤ M.rounded false x :=
  ceil_mono M.den (Int.mul_le_mul_of_nonneg_left (M.profile_le x) (Int.le_of_lt c.den_pos))

theorem rounded_hit {x : Site} (hx : ¬ M.Q x) : M.rounded true x = M.rounded false x := by
  unfold rounded rescale profile
  rw [(M.noQ hx).2]

theorem rounded_affine {e : Int} (hm : f.m = 0) (eq : c.den*M.a = M.d*e) (i : Bool) :
    Affine f.p f.q (times e f.indexY) (M.rounded i) := by
  intro x t
  have scaled : c.den*dot M.vector t = M.d*dot (times e f.indexY) t := by
    have h : dot M.vector t = M.d*f.m*dot f.indexZ t + M.a*dot f.indexY t := by
      simp only [vector,shift,times,dot]
      grind
    rw [h,hm,Int.mul_zero,Int.zero_mul,Int.zero_add,← Int.mul_assoc,eq]
    simp only [dot,times]
    grind
  unfold rounded rescale
  rw [M.affine,Int.mul_add,scaled,ceil_shift M.den]

theorem rounded_pos (h : f.Perturb b (M.profile false) M.d (fun _ => True) 1) :
    f.Perturb b (M.rounded false) c.den (fun _ => True) 1 :=
  h.rescale M.den c.den_pos

theorem rounded_neg (h : f.Perturb b (M.profile false) M.d M.Q (-1)) :
    f.Perturb b (M.rounded false) c.den (fun x => M.rounded true x < M.rounded false x) (-1) := by
  apply (h.rescale M.den c.den_pos).restrict
  intro x hx
  apply Classical.byContradiction
  intro e
  have := M.rounded_hit e
  omega

end Arena.Alt.Face.Match
