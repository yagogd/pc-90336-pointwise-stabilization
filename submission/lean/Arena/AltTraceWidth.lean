import Arena.AltTraceReady
import Arena.PointStripData

/-! The generated masks cannot introduce a bit high on the far side
of a different ray. The sampling distance already separates all
nonparallel lanes. -/
namespace Arena.Alt.Trace
open Arena.Point Arena.Slope

variable {b : Field} {H F U V W G : Signed} {ns vs : List Site}
  {p q D A B k : Nat} {X Y : Site} {rs : Rays} {base bits : Region} {f : Face} {hi : Bool}

def Separate (rs : Rays) (X Y : Site) : Prop :=
  ∀ r ∈ rs, r.2 = Y ∨ projection r.2 X ≠ 0

def Adds (base bits : Region) (A : Nat) (rs : Rays) : Prop :=
  (∀ x, base x = true → bits x = true) ∧
  ∀ x, bits x ≠ base x → ∃ r ∈ rs, Lane r.1 r.2 A x

theorem mask_adds (ns : List Site) (p q D A : Nat) (rs : Rays) (base : Region)
    (t : Finite.Table) : Adds base (mask ns p q D A rs base t) A rs :=
  ⟨fun _ h => mask_includes h,fun _ h => mask_restricted h⟩

theorem Adds.ge (ad : Adds base bits A rs) (H : Signed) (x : Site) :
    marked H base x ≤ marked H bits x := by
  have h := ad.1 x
  unfold marked
  cases a : base x <;> cases b : bits x <;> simp [a,b] at h ⊢

theorem Adds.away (ad : Adds base bits A rs) (hp : 0 < p) (hq : 0 < q)
    (sep : Separate rs X Y) (orth : projection Y X = 0)
    (ns vs : List Site) (D : Nat) (H : Signed) (x : Site) (hx : A < (projection Y x).natAbs) :
    maskTrace ns vs p q D A rs H bits X x = maskTrace ns vs p q D A rs H base X x := by
  let i := sampleIndex (names ns rs) vs (depth D A) x
  let k := period p q rs
  let z := shift x (times i (times k X))
  have same : bits z = base z := by
    apply Classical.byContradiction
    intro ne
    obtain ⟨r,mem,⟨near,_⟩⟩ := ad.2 z ne
    rcases sep r mem with eq|nz
    · unfold z at near; rw [eq,constant_row orth] at near; omega
    · have h := size_mem (name_snd mem ns) x
      have reach : depth D A + (projection r.2 x).natAbs < i := by
        unfold i sampleIndex
        rw [Nat.add_mul]
        omega
      have c := magnitude X x _ reach (period_pos hp hq rs)
      change (projection r.2 (shift x (times i (times (period p q rs) X)))).natAbs ≤ A at near
      rcases Int.lt_or_gt_of_ne nz with l|l
      · have := c.2 l; unfold depth at this; omega
      · have := c.1 l; unfold depth at this; omega
  change marked H bits z = marked H base z
  unfold marked; rw [same]

theorem tangent_ne (f : Face) : f.T ≠ O := lattice_ne f.hp f.hq (face_t_ne f)

theorem tangent_det (f : Face) (hi : Bool) : determinant f.T (faceAxis f hi) ≠ 0 :=
  axis_independent f hi (self_pos (tangent_ne f))

theorem face_width (f : Face) (hi : Bool) (R : Nat) :
    ∃ B : Nat, ∀ x, (projection (faceAxis f hi) x).natAbs ≤ R → (f.Y x).natAbs ≤ B := by
  let Y := faceAxis f hi
  let m := f.area * orient hi
  have sp (i : Site) : 1 * dot (fullSlope f.p f.q Y) i = m * determinant f.t i := by
    have e : dot (fullSlope f.p f.q Y) i = dot Y (lattice f.p f.q i) := by
      simp only [dot,fullSlope,lattice]; grind
    rw [Int.one_mul,e,show dot Y _ = _ from faceAxis_period f hi i,← Int.mul_assoc]
  obtain ⟨C,hC⟩ := level_compare f.hp f.hq (affine_dot f.p f.q Y) sp
  have nz : 1 ≤ m.natAbs := by
    have p := f.area_pos
    cases hi <;> simp [m,orient] <;> omega
  refine ⟨R+C,?_⟩
  intro x hx
  have h := hC x
  rw [Int.one_mul] at h
  have cost := Nat.mul_le_mul_right (f.Y x).natAbs nz
  rw [Nat.one_mul,← Int.natAbs_mul] at cost
  change (projection (faceAxis f hi) x - m * f.Y x).natAbs ≤ C at h
  omega

end Arena.Alt.Trace
