import Arena.PointSharp
import Arena.PointStripSound
import Arena.TiltLine

/-!
Input for one end of the pinned strip, extracted from the two-sided
Levine tests. The selected phase need not itself have a global cylinder
realization. Accessibility at the same increment gives the lower bound.
-/
namespace Arena.Point

open Arena.Slope

structure SideInfo (b : Field) (p q : Nat) (X Y : Site) (H : Signed) where
  c : Field
  F : Signed
  a : Nat
  v : Site
  det : determinant X Y ≠ 0
  phase : PhaseData b c p q F
  aff : Affine p q v F
  rate : liftSlope p q v = times a Y
  low : ∃ K : Nat, ∀ x, -(K : Int) ≤ H x - F x
  high : ∃ K : Nat, Ceiling (Side Y) F H 0 K
  zero : a = 0 → SidePolar c Y
  pos : 0 < a → ∃ u, 0 < projection Y u ∧ Polar c u ∧
    (¬ ReverseOffer c p q X Y false) ∧ (¬ ReverseOffer c p q (neg X) Y false)

variable {b c a : Field} {f : Face} {D R p q : Nat} {hi : Bool}
    {d H F : Signed} {v X Y : Site} {xs : List (Site × Nat)}

theorem axis_flip (f : Face) (hi : Bool) : faceAxis f (!hi) = neg (faceAxis f hi) := by
  rw [faceAxis,faceAxis,orient_flip]
  simp [liftSlope,times,neg,Int.neg_mul]

theorem seg_slope_rate (s : Segment p q R f) (hi : Bool) :
    liftSlope f.p f.q (segSlope f hi) = times (EndRate f hi).natAbs (faceAxis f hi) := by
  have eq : ((EndRate f hi).natAbs:Int) * orient hi = EndRate f hi := by
    have := s.lo
    have := s.hi
    cases hi <;> simp only [orient,EndRate,Bool.false_eq_true,ite_true,ite_false,
      Int.mul_one,Int.mul_neg] <;> omega
  unfold segSlope faceAxis
  apply Prod.ext <;> simp only [liftSlope,times,← Int.mul_assoc,eq]

theorem side_info (env : Finite.PinnedEnvelope b (Finite.sources xs) a H)
    (u : Setting b f.p f.q D d) (s : Segment p q R f) (bar : Bar b f) (hi : Bool) :
    Nonempty (SideInfo b f.p f.q f.axisZ (faceAxis f hi) H) := by
  have tests : SegmentTests b D f := ⟨s.zero,Alt.Face.faceTest_sound u.per (bar.face u D),
    Alt.Face.faceTest_sound (f:=backFace f) u.per (bar.reverse.face u D),
    fun i => Alt.sideOK_sound u.per s (bar.side u s i)⟩
  have supply := (Alt.sideOK_iff u.per hi).mp (bar.side u s hi)
  have acc := (bar.ends hi).accessible u.stable
  have det := axis_independent f hi (side_axis_pos f)
  split at supply
  next hz =>
    obtain ⟨F,c,af,phase,polar⟩ := supply
    rw [← hz] at af
    refine ⟨⟨c,F,0,_,det,phase,af,?_,pinned_lower env f.hp f.hq acc af,
      tests.sharp u.per s.bound u.stable u.grad env.localize af,
      fun _ => polar,fun e => False.elim (by omega)⟩⟩
    simp [hz,liftSlope,O]
  next hn =>
    obtain ⟨F,c,t,af,phase,dir⟩ := supply
    refine ⟨⟨c,F,(EndRate f hi).natAbs,_,det,phase,af,seg_slope_rate s hi,
      pinned_lower env f.hp f.hq acc af,tests.sharp u.per s.bound u.stable u.grad env.localize af,
      ?_,fun _ => ⟨t,dir⟩⟩⟩
    intro e
    have eq : EndRate f hi = 0 := by omega
    exact False.elim (hn (by rw [segSlope,eq,times_zero]))

theorem strip_sides (env : Finite.PinnedEnvelope b (Finite.sources xs) a H)
    (u : Setting b p q D d) (thin : ¬ HasArea b p q)
    (nonzero : ∃ v, Linked b p q v ∧ v ≠ O) :
    ∃ X Y, Nonempty (SideInfo b p q X Y H) ∧ Nonempty (SideInfo b p q X (neg Y) H) := by
  obtain ⟨f,s,h,l,line,ends⟩ := u.segment_linked thin nonzero
  have bar : Bar b f := ⟨s.zero,h,l,line,ends⟩
  have uf : Setting b f.p f.q D d := by rw [s.grid.1,s.grid.2]; exact u
  refine ⟨f.axisZ,faceAxis f true,?_,?_⟩
  · have := side_info env uf s bar true
    rwa [s.grid.1,s.grid.2] at this
  · have := side_info env uf s bar (!true)
    rwa [axis_flip,s.grid.1,s.grid.2] at this

namespace SideInfo

variable (s : SideInfo b p q X Y H)

theorem gain : ∀ x, dot (liftSlope p q s.v) x = (s.a:Int)*projection Y x := by
  intro x
  rw [s.rate,dot_left]
  rfl

theorem error : ∃ B : Nat, ∀ x,
    ((p:Int)*q*s.F x - (s.a:Int)*projection Y x).natAbs ≤ B := by
  obtain ⟨B,hB⟩ := s.aff.error s.phase.hp s.phase.hq
  exact ⟨B,fun x => by rw [← s.gain]; exact hB x⟩

theorem coercive (pos : 0 < s.a) : Coercive (Side Y) s.F Y := by
  apply affine_coercive s.phase.hp s.phase.hq s.aff 1
  intro x hx
  rw [s.gain,Int.natCast_one,Int.one_mul]
  have h := Int.mul_le_mul_of_nonneg_right (show (1:Int) ≤ s.a by omega)
    (show 0 ≤ projection Y x from hx)
  rwa [Int.one_mul] at h

theorem bounded (N : Int) :
    ∃ M : Int, ∀ x, (0 < s.a → projection Y x ≤ N) → s.F x ≤ M := by
  obtain ⟨B,hB⟩ := s.error
  have hk : 1 ≤ (p:Int)*q := Int.mul_pos (by have := s.phase.hp; omega) (by have := s.phase.hq; omega)
  refine ⟨max 0 ((s.a:Int)*N+B),?_⟩
  intro x hx
  have le : (s.a:Int)*projection Y x ≤ (s.a:Int)*N := by
    by_cases zero : s.a = 0
    · simp [zero]
    exact Int.mul_le_mul_of_nonneg_left (hx (by omega)) (by omega)
  have := hB x
  by_cases small : s.F x ≤ 0
  · omega
  have cmp := Int.mul_le_mul_of_nonneg_right hk (show 0 ≤ s.F x by omega)
  rw [Int.one_mul] at cmp
  omega

theorem direction : ∃ u, 0 < projection Y u ∧ Polar s.c u := by
  by_cases pos : 0 < s.a
  · obtain ⟨u,hu,pol,_⟩ := s.pos pos
    exact ⟨u,hu,pol⟩
  obtain ⟨u,up⟩ := exists_positive (det_nz (det_swap s.det))
  refine ⟨u,up,?_⟩
  rintro n hn ⟨T,L,_,fort,lo,_⟩
  exact s.zero (by omega) u (Int.le_of_lt up) n hn ⟨T,L,fort,lo⟩

end SideInfo

end Arena.Point
