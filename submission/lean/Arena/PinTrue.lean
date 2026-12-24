import Arena.PinPrepare
import Arena.AltTracePlain

/-! Extra statements used only on the true envelope. In particular
the recognition procedure need never check the direction of polarity
or the general maximality of the affine piece. -/
namespace Arena.Pinned
open Arena.Point Arena.Slope

structure Genuine (b : Field) (p q : Nat) (xs : List (Site × Nat)) (V : List Site)
    (H : Signed) (e : Panel) : Prop where
  check : ∃ N, PanelCheck b p q xs H N e
  cone : ∀ x, Cone e.X e.Y 0 x ↔ MaxAt V e.v (liftSlope p q x)
  direction : ∃ c u, PhaseData b c p q e.f ∧ Polar c u ∧ u ≠ O ∧
    0 ≤ projection e.X u ∧ 0 ≤ projection e.Y u

variable {b c a : Field} {xs : List (Site × Nat)} {H g h f : Signed}
  {p q D J d N R : Nat} {X Y z v : Site} {i j M L m : Int} {e : Panel}
  {V : List Site} {B : Site → Prop}

theorem Fixed.local (fixed : Fixed H f m X Y)
    (loc : Local b H) (hp : 0 < p) (hq : 0 < q) (per : Axial b p q)
    (det : determinant X Y ≠ 0) (af : Affine p q v f) : Local b f := by
  obtain ⟨R,hr⟩ := fixed
  apply local_closure
  intro r
  let T := (R:Int) + (radius X*r : Nat) + (radius Y*r : Nat)
  obtain ⟨i,hi⟩ := lattice_deep hp hq det T
  have pi : Period b (lattice p q i) := per.period i.1 i.2
  refine ⟨_,(loc.move pi).plus (-m-dot v i),?_⟩
  intro x hx
  have use : Cone X Y R (shift x (lattice p q i)) := by
    have ux : (projection X x).natAbs ≤ radius X*r := dot_bound X x hx
    have uy : (projection Y x).natAbs ≤ radius Y*r := dot_bound Y x hx
    unfold Cone
    rw [projection_shift,projection_shift]
    unfold depth T at hi
    omega
  have := hr _ use
  have : f (shift x (lattice p q i)) = f x + dot v i := af x i
  omega

theorem PanelCheck.fixed (check : PanelCheck b p q xs H N e) : Fixed H e.f e.m e.X e.Y :=
  ⟨N,fun x hx => Int.sub_eq_iff_eq_add'.mpr (check.flat x hx)⟩

theorem Genuine.joinable (tr : Genuine b p q xs V H e)
    (loc : Local b H) (hp : 0 < p) (hq : 0 < q) (per : Axial b p q)
    (plain : e.wall = false) : Alt.Trace.Joinable b p q V H e := by
  obtain ⟨_,check⟩ := tr.check
  exact ⟨check.2.1,check.fixed.local loc hp hq per check.1 check.2.1,check.fixed,
    (check.plain plain).1,tr.cone,check.1⟩

theorem Genuine.peak (tr : Genuine b p q xs V H e)
    (env : Finite.PinnedEnvelope b (Finite.sources xs) a H)
    (hp : 0 < p) (hq : 0 < q) (per : Axial b p q) (stable : Stable b)
    (grad : GradientBound b D) (wall : e.wall = true) : FinitePeak b e.f e.X e.Y := by
  obtain ⟨_,check⟩ := tr.check
  have af0 : Affine p q O (fun _ => 0) := by
    intro x i; simp [dot,O]
  obtain ⟨_,d,_,_,_,cliff⟩ := check.wall wall per stable grad af0
  apply check.fixed.finitePeak env hp hq per grad check.1 check.2.1 cliff.pos
  rw [cone_swap]
  exact ⟨d,fun h phys _ r V top => cliff.jump h phys.1 r V top⟩

theorem Genuine.chamber (tr : Genuine b p q xs V H e)
    (inB : ∀ x, Cone e.X e.Y N x → B x) (a : Field) :
    Exterior.Chamber (res b H) (Locked xs a H) B e.X e.Y := by
  obtain ⟨R,check⟩ := tr.check
  obtain ⟨c,u,phase,polar,ne,nx,ny⟩ := tr.direction
  let K := ((R+N+radius e.X+radius e.Y+radius e.X*Finite.sourceRadius xs : Nat) : Int)
  refine ⟨check.1,c,p,q,u,K,phase.hp,phase.hq,phase.per,phase.stable,polar,ne,nx,ny,?_⟩
  intro x hx hy
  unfold K at hx hy
  refine ⟨inB x (by unfold Cone; omega),?_,?_⟩
  · intro l
    have : (projection e.X x).natAbs ≤ radius e.X*Finite.sourceRadius xs :=
      dot_bound _ _ (Finite.sources_bound l.1)
    omega
  · have eq (y : Site) (a : Adj x y) : H y = e.f y + e.m := check.flat y (by
      have := projection_step e.X a.symm
      have := projection_step e.Y a.symm
      unfold Cone; omega)
    have h : H x = e.f x + e.m := check.flat x (by unfold Cone; omega)
    rw [← phase.residual x]
    unfold res
    rw [h,eq _ (.inl rfl),eq _ (.inr (.inl rfl)),eq _ (.inr (.inr (.inl rfl))),
      eq _ (.inr (.inr (.inr rfl)))]
    omega

#print axioms Genuine.chamber
#print axioms Genuine.peak
end Arena.Pinned
