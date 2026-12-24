import Arena.WorkLevels
import Arena.WorkGround
import Arena.PointDecline
import Arena.PointSeed

/-! Robustness in the sense of finite total activity for every mass
at one site. Two obstructions must be excluded, infinite activity at
a site and infinite binary growth. -/

namespace Arena.Work
open Slope Point

variable {b : Field} {p q : Nat} {u : Site}

/-- Existence of a direction of escape for the binary process. -/
def OpenDirection (b : Field) := ∃ u : Site, u ≠ O ∧ Polar b u

def Robust (b : Field) := ∀ m : Nat, 0 < m → FiniteWork (add b O m)

/-- The displacement of a pump belongs to the full-front polar. -/
theorem polar_of_pump (per : Axial b p q) (hp : 0 < p) (hq : 0 < q)
    {A : Site → Prop} (small : Exterior.Bounded A) {Y : Site}
    (pump : Shoots (fun x => b x) A Y) : OpenDirection b := by
  obtain ⟨r,v,L,g⟩ := pump
  refine ⟨v,fun e => ?_,fun n high ff => ?_⟩
  · have := g.rise
    simp [e,projection,O] at this
  · obtain ⟨x,hx⟩ := g.nonempty
    obtain ⟨M,hm⟩ := cut per hp hq small ff
    let k := (M - projection n x).natAbs + 1
    have := hm _ (g.advance k x hx)
    rw [projection_shift,projection_times] at this
    have ge := Int.mul_le_mul_of_nonneg_left (show 1 ≤ projection n v from high)
      (Int.natCast_nonneg k)
    rw [Int.mul_one] at ge
    dsimp only [k] at *
    omega

/-- A finite seed in a suitable corner reaches points arbitrarily far
away if the polar contains a nonzero vector. -/
theorem infinite_seed (per : Axial b p q) (hb : Stable b) (hp : 0 < p) (hq : 0 < q)
    (openDir : OpenDirection b) : ∃ A : Site → Prop, Exterior.Bounded A ∧
      ¬ Exterior.Bounded (Fire (fun x => b x) A) := by
  obtain ⟨u,ne,pol⟩ := openDir
  have pos := self_pos ne
  have det : determinant (perp u) u ≠ 0 := by
    have eq : determinant (perp u) u = -projection u u := by
      simp only [perp,determinant,projection]; grind
    omega
  obtain ⟨K,force⟩ := polar_positive hp hq hb per det ne
    (by rw [projection_perp]; omega) (Int.le_of_lt pos) pol
  let A := SeedBox (perp u) u 0 (0+K)
  let F := Fire (fun x => (b x : Int)) A
  refine ⟨A,⟨(radius (perp u) + radius u)*K,?_⟩,?_⟩
  · intro x hx
    apply NearBox.radius_bound det
    unfold A SeedBox at hx
    constructor <;> omega
  · rintro ⟨R,hr⟩
    have pay (x) (_ : 0 < projection (perp u) x) (_ : 0 < projection u x)
        (h : ¬ F x) : Quota b (fun y => ¬ F y) x := by
      have k : (b x : Int) + (incoming (off (fun y => ¬ F y)) x : Int) ≤ 3 :=
        Grow.out (c := fun y => b y) (A := A) (U := fun _ => True) h trivial
      unfold Quota
      omega
    have reach := (force 0 (fun y => ¬ F y) pay
      (fun _ hx no => no (Grow.seed hx))).2 pos
    obtain ⟨_,x,path,_,far⟩ := reach (radius u * R : Nat)
    have hx : F x := Classical.byContradiction path.finish
    exact Nat.not_lt_of_ge (hr x hx) (Pinned.far_site u R x far)

theorem direction_iff (per : Axial b p q) (hb : Stable b) (hp : 0 < p) (hq : 0 < q) :
    OpenDirection b ↔ ∃ A : Site → Prop, Exterior.Bounded A ∧
      ¬ Exterior.Bounded (Fire (fun x => b x) A) := by
  refine ⟨infinite_seed per hb hp hq,?_⟩
  rintro ⟨A,small,large⟩
  obtain ⟨_,pump⟩ := (escape per hb hp hq small).mp large
  exact polar_of_pump per hp hq small pump

theorem robust_only (per : Axial b p q) (hb : Stable b) (hp : 0 < p) (hq : 0 < q)
    (h : Robust b) : (¬ Explosive b) ∧ ¬ OpenDirection b := by
  constructor
  · rintro ⟨m,hm,inf⟩
    exact finite_pc (h m hm) (inf O)
  · intro openDir
    obtain ⟨A,⟨R,hr⟩,big⟩ := infinite_seed per hb hp hq openDir
    obtain ⟨m,hm,force⟩ := positive_box b R
    obtain ⟨v,hv,M,bound⟩ := finite_iff_certificate.mp (h m hm)
    have seed (x) (hx : A x) : 0 < v x := by
      have := hr x hx
      unfold radius at this
      exact force v hv x (by omega) (by omega)
    exact big ⟨M,fun x hx => bound x (first_level (xs := [(O,m)]) hv seed x hx)⟩

theorem all_lists (per : Axial b p q) (hb : Stable b) (hp : 0 < p) (hq : 0 < q)
    (no : (¬ Explosive b) ∧ ¬ OpenDirection b) (xs : List (Site × Nat)) :
    FiniteWork (deposit b xs) := by
  have pc : ¬ InfiniteAt (deposit b xs) O :=
    fun h => no.1 ((explosive_iff_some_list _).mpr ⟨xs,propagates h⟩)
  apply Classical.byContradiction
  intro fail
  obtain ⟨l,_,_,_,pump⟩ := (infinite_iff_pump per hb hp hq pc).mp fail
  exact no.2 (polar_of_pump per hp hq (bounded_list l) pump)

theorem robust_iff (per : Axial b p q) (hb : Stable b) (hp : 0 < p) (hq : 0 < q) :
    Robust b ↔ (¬ Explosive b) ∧ ¬ OpenDirection b :=
  ⟨robust_only per hb hp hq,fun no m _ => all_lists per hb hp hq no [(O,m)]⟩

theorem robust_lists (per : Axial b p q) (hb : Stable b) (hp : 0 < p) (hq : 0 < q) :
    Robust b ↔ ∀ xs, FiniteWork (deposit b xs) :=
  ⟨fun h => all_lists per hb hp hq (robust_only per hb hp hq h),
    fun h m _ => h [(O,m)]⟩

end Arena.Work
