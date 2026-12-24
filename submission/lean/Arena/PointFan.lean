import Arena.PointEdge
import Arena.PointFalls

/-!
Sufficiency of a finite cover by certified faces. No common bound on
the heights of physical fields is assumed. The ray and the attaining
site can both depend on the field. The positional error is uniform.
-/
namespace Arena.Point

open Arena.Slope

variable {b : Field} {f : Face} {D R B K : Nat} {hi : Bool}
    {M : Int} {h : Signed} {L : List (Entry b D R)}

def Wing.limit (w : Wing b D R f hi) (K : Nat) : Prop :=
  (∀ x, w.g x ≤ ↑(R*radius x) + (K:Int)) ∧ ∀ h M, Held b h → SlopeBound h D →
    RayBound f h M → RayBound w.other h M → Ceiling w.zone w.g h 0 (M+K)

theorem Wing.limit_exists (w : Wing b D R f hi) :
    ∃ B, ∀ K ≥ B, w.limit K := by
  obtain ⟨A,speed⟩ := w.weight
  obtain ⟨C,cap⟩ := w.ceiling
  refine ⟨A+C,?_⟩
  intro K large
  constructor
  · intro x
    have := speed x
    omega
  · intro h M held slope left right x hx
    have := cap h M held slope left right x hx
    omega

theorem Entry.limit_exists (e : Entry b D R) :
    ∃ B, ∀ K ≥ B, ∀ hi, (e.wing hi).limit K := by
  obtain ⟨A,hA⟩ := (e.wing false).limit_exists
  obtain ⟨C,hC⟩ := (e.wing true).limit_exists
  refine ⟨A+C,?_⟩
  intro K large hi
  cases hi
  · exact hA K (by omega)
  · exact hC K (by omega)

theorem uniform_limit (L : List (Entry b D R)) :
    ∃ K : Nat, ∀ e ∈ L, ∀ hi, (e.wing hi).limit K := by
  obtain ⟨K,hK⟩ := finite_sync (fun e : Entry b D R => fun k => ∀ hi, (e.wing hi).limit k)
    Entry.limit_exists L
  exact ⟨K,hK K (Nat.le_refl _)⟩

theorem uniform_bound (L : List (Entry b D R)) (K : Nat) :
    ∃ B : Nat, ∀ e ∈ L, ∀ h M, Follows e K h M → M ≤ B := by
  let P (e : Entry b D R) (n : Nat) := ∀ h M, Follows e K h M → M ≤ n
  have large (e : Entry b D R) : ∃ n, ∀ m ≥ n, P e m := by
    obtain ⟨n,cap⟩ := e.peak_bound K
    exact ⟨n,fun _ le h M a => by have := cap h M a; omega⟩
  obtain ⟨B,hB⟩ := finite_sync P large L
  exact ⟨B,hB B (Nat.le_refl _)⟩

theorem Covers.hit (cover : Covers L) (held : Held b h) :
    ∃ M, (∃ e ∈ L, MatchRay e.face h M) ∧ ∀ e ∈ L, RayBound e.face h M := by
  obtain ⟨e,he,_⟩ := cover.2 O
  let P (a : Entry b D R × Int) := a.1 ∈ L ∧ 0 ≤ a.2
  let F (a : Entry b D R × Int) := h (times a.2 a.1.face.T) - a.1.face.m*a.2
  obtain ⟨A,hA⟩ := held.1.2
  have upper (a : Entry b D R × Int) (ha : P a) : F a ≤ A := by
    have := hA (times a.2 a.1.face.T)
    have := Int.mul_nonneg a.1.face.nonneg ha.2
    unfold F
    omega
  obtain ⟨a,ha,best⟩ := intMax P F (e,0) ⟨he,Int.le_refl _⟩ A upper
  exact ⟨_,⟨a.1,ha.1,a.2,ha.2,rfl⟩,fun d hd j hj => best (d,j) ⟨hd,hj⟩⟩

theorem Covers.growth (cover : Covers L) :
    ∃ C : Nat, ∀ h, Held b h → SlopeBound h D → (∃ U, ∀ x, U ≤ h x) →
      ∀ x, h x ≤ ↑(R*radius x) + (C:Int) := by
  obtain ⟨K,limits⟩ := uniform_limit L
  obtain ⟨B,bound⟩ := uniform_bound L K
  refine ⟨B+K+K,?_⟩
  intro h held slope floor
  obtain ⟨M,⟨e,he,hit⟩,ray⟩ := cover.hit held
  have ceiling (a : Entry b D R) (ha : a ∈ L) (i : Bool) :
      Ceiling (a.wing i).zone (a.wing i).g h 0 (M+K) := by
    obtain ⟨d,hd,eq⟩ := cover.1 a ha i
    have other := ray d hd
    rw [eq] at other
    exact (limits a ha i).2 h M held slope (ray a ha) other
  have top := bound e he h M ⟨held,slope,floor,hit,ceiling e he⟩
  intro x
  obtain ⟨d,hd,i,hx⟩ := cover.2 x
  have := ceiling d hd i x hx
  have := (limits d hd i).1 x
  omega

/-- The criterion for a nontrivial fan, including the two half-planes
of a segment. The two extremal rates may have arbitrary signs. -/
theorem Covers.regular (cover : Covers L) : ∃ C, RegularGrowth b D R C := by
  obtain ⟨C,growth⟩ := cover.growth
  refine ⟨C,?_⟩
  intro w stab small lip x
  let h (z : Site) := (w O:Int)-w z
  have held : Held b h := ⟨of_stabilizer stab (w O),by simp [h]⟩
  have slope : SlopeBound h D := by
    intro x y e
    unfold h
    have := lip x y e
    omega
  obtain ⟨A,hA⟩ := small
  have floor : ∃ U, ∀ x, U ≤ h x := ⟨-(A:Int),fun y => by have := hA y; unfold h; omega⟩
  have d := growth h held slope floor x
  unfold h at d
  omega

end Arena.Point
