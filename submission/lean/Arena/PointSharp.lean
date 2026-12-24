import Arena.PointSegment
import Arena.PointWedge
import Arena.FinitePins

/-!
The uniform additive bound precedes the final radial estimate in the
explosion theorem. It holds on each wing and passes to local limits.
-/
namespace Arena.Point

open Arena.Slope

variable {b a : Field} {f : Face} {D R p q : Nat} {hi : Bool}
    {L : List (Entry b D R)} {g h : Signed} {v : Site} {xs : List (Site × Nat)}

theorem Covers.wings (cover : Covers L) (hb : Stable b) (hd : GradientBound b D) :
    ∃ K : Nat, ∀ h, Local b h → ∀ e ∈ L, ∀ hi,
      Ceiling (e.wing hi).zone (e.wing hi).g h 0 (h O + K) := by
  obtain ⟨K,limits⟩ := uniform_limit L
  obtain ⟨B,bound⟩ := uniform_bound L K
  refine ⟨B+K,?_⟩
  intro h loc a ha i x hx
  obtain ⟨g,hg,eq⟩ := loc (radius x)
  let u := fun y => max (g y - g O) 0
  have held : Held b u := hg.hold.join (Held.zero hb)
  have slope := held.1.local.slope hd
  have floor : ∃ U, ∀ y, U ≤ u y := ⟨0,fun _ => Int.le_max_right ..⟩
  obtain ⟨M,⟨e,he,hit⟩,ray⟩ := cover.hit held
  have ceiling (d : Entry b D R) (hd : d ∈ L) (j : Bool) :
      Ceiling (d.wing j).zone (d.wing j).g u 0 (M+K) := by
    obtain ⟨w,hw,eq'⟩ := cover.1 d hd j
    have other := ray w hw
    rw [eq'] at other
    exact (limits d hd j).2 u M held slope (ray d hd) other
  have top := bound e he u M ⟨held,slope,floor,hit,ceiling e he⟩
  have now := ceiling a ha i x hx
  unfold u at now
  rw [eq x (Nat.le_refl _),eq O (by simp [O,radius])] at now
  omega

theorem affine_comparison (hp : 0 < p) (hq : 0 < q)
    (ag : Affine p q v g) (ah : Affine p q v h) :
    ∃ K : Nat, ∀ x, (g x - h x).natAbs ≤ K := by
  obtain ⟨K,ok⟩ := finite_label hp hq (fun r => g r - h r)
  refine ⟨K,?_⟩
  intro x
  rw [ag.expand hp hq x,ah.expand hp hq x,Int.add_sub_add_right]
  exact ok x

theorem pinned_lower (env : Finite.PinnedEnvelope b (Finite.sources xs) a h)
    (hp : 0 < p) (hq : 0 < q) (acc : Accessible b p q v) (ag : Affine p q v g) :
    ∃ K : Nat, ∀ x, -(K : Int) ≤ h x - g x := by
  obtain ⟨f,af,real⟩ := acc
  obtain ⟨C,bound⟩ := finite_signed_bound f (Finite.sourceRadius xs)
  obtain ⟨K,comp⟩ := affine_comparison hp hq af ag
  have pin : Finite.Capped (Finite.sources xs) a (fun x => f x + -(C:Int)) := by
    intro x hx
    have r := Finite.sources_bound hx
    have := bound x (by unfold Box; unfold radius at r; omega)
    dsimp only
    omega
  refine ⟨K+C,?_⟩
  intro x
  have := env.major_local (real.plus (-(C:Int))) pin x
  have := comp x
  omega

theorem SegmentTests.sharp (tests : SegmentTests b D f) (per : Axial b f.p f.q)
    (bound : ∀ i, radius (segSlope f i) ≤ R) (hb : Stable b) (hd : GradientBound b D)
    (loc : Local b h) (ag : Affine f.p f.q (segSlope f hi) g) :
    ∃ K : Nat, Ceiling (Side (faceAxis f hi)) g h 0 K := by
  obtain ⟨e,front,ef⟩ := tests.entry per bound
  obtain ⟨d,back,df⟩ := tests.reverse.entry per (R:=R)
    (fun i => by rw [back_slope]; exact bound _)
  have cover : Covers [e,d] := by
    constructor
    · intro a ha i
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl|rfl
      · exact ⟨d,by simp,back.trans (ef i).1.symm⟩
      · exact ⟨e,by simp,by rw [(df i).1,back_involution,front]⟩
    · intro x
      refine ⟨e,List.mem_cons_self,?_⟩
      by_cases test : 0 ≤ dot (faceAxis f true) x
      · exact ⟨true,by rw [(ef true).2]; exact test⟩
      · refine ⟨false,?_⟩
        rw [(ef false).2]
        change 0 ≤ dot (faceAxis f false) x
        rw [faceAxis_eval] at test ⊢
        simp [orient] at test ⊢
        omega
  obtain ⟨K,strong⟩ := cover.wings hb hd
  have upper := strong h loc e List.mem_cons_self hi
  rw [(ef hi).2] at upper
  have same : (e.wing hi).v = segSlope f hi := by
    apply segSlope_unique tests.zero
    rw [← front]
    exact ⟨(e.wing hi).along,(e.wing hi).rate⟩
  have aff := (e.wing hi).aff
  rw [same,congrArg Alt.Face.p front,congrArg Alt.Face.q front] at aff
  obtain ⟨B,cmp⟩ := affine_comparison f.hp f.hq aff ag
  refine ⟨(h O).natAbs + K + B,?_⟩
  intro x hx
  have := upper x hx
  have := cmp x
  omega

end Arena.Point
