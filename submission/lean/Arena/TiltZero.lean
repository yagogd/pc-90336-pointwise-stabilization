import Arena.TiltFront
import Arena.Point

/-! Any affine phase at the origin is bounded. All of its compatible
integral increments are therefore linked without any interior hypothesis. -/
namespace Arena.Slope

open Arena.Point

variable {b c : Field} {p q D r : Nat} {s t x y v w a z i e n : Site}
  {F G H d f g : Signed} {l : Template} {k A B : Int}

theorem flat_normal (hp : 0 < p) (hq : 0 < q) (af : Affine p q O f)
    (bound : ∀ w, Linked b p q w → dot w i ≤ 0) : NormalAt b p q f O i := by
  intro w h
  rw [dot_symm O,dot_zero]
  apply bound
  rcases h with lw|⟨l,pl,vl,lf,mw⟩
  · exact lw
  · exact flat_link hp hq pl vl ⟨f,af,lf⟩ mw

theorem lattice_ne (hp : 0 < p) (hq : 0 < q) (ne : i ≠ O) : lattice p q i ≠ O :=
  full_ne hp hq ne

theorem no_free (hp : 0 < p) (hq : 0 < q) (af : Affine p q v f)
    (h : NormalAt b p q f v i) (ne : i ≠ O) : ¬ FreePhase b p q f := by
  intro free
  let t := lattice p q i
  obtain ⟨F,_,_,aF,_,_,quota,_⟩ := (free O (neg t) false).affine
  rw [show neg (neg t) = t by simp [neg]] at aF
  have pos : 0 < dot (fullSlope p q t) i := by
    rw [← physical_as_index]; exact norm_pos (lattice_ne hp hq ne)
  have cq (x : Site) : SQuota (res b f) (fun y => F x ≤ F y) x :=
    (quota x).mono (fun y _ h => h.1)
  obtain ⟨w,mw,gt⟩ := quota_mate hp hq af aF cq pos
  exact Int.not_le_of_gt gt (h w (.inr mw))

theorem Setting.zero_phase (u : Setting b p q D d) (ne : i ≠ O)
    (bound : ∀ w, Linked b p q w → dot w i ≤ 0) :
    ∃ f c, Affine p q O f ∧ PhaseData b c p q f ∧ Recurrent c :=
  zero_normalize u.stable u.hp u.hq u.per u.grad (fun _ af _ =>
    no_free u.hp u.hq af (flat_normal u.hp u.hq af bound) ne)

theorem flat_polar (af : Affine p q O f) (phase : PhaseData b c p q f)
    (bound : ∀ w, Linked b p q w → dot (liftSlope p q w) x ≤ 0) : Polar c x := by
  let i := liftSlope p q x
  have cut : ∀ w, Linked b p q w → dot w i ≤ 0 := by
    intro w lw
    have := bound w lw
    have eq : dot w i = dot (liftSlope p q w) x := by simp only [i,liftSlope,dot]; grind
    rwa [eq]
  have pol := (flat_normal phase.hp phase.hq af cut).polar af phase
  intro n pos
  apply pol
  change 0 < dot n (lattice p q i)
  have eq : dot n (lattice p q i) = (p:Int)*q*projection n x := by
    simp only [i,lattice,projection,liftSlope,dot]; grind
  have := phase.hp; have := phase.hq
  rw [eq]; exact Int.mul_pos (Int.mul_pos (by omega) (by omega)) pos

theorem flat_rep (af : Affine p q O f) (phase : PhaseData b c p q f) :
    ∃ z, Axial z p q ∧ Represents b c z := by
  obtain ⟨B,hB⟩ := finite_signed_bound f (p+q)
  have small (x : Site) : f x ≤ B := by
    have := hB (repOf p q x)
      (by have := rep_radius phase.hp phase.hq x; unfold Box; unfold radius at this; omega)
    rw [af.expand phase.hp phase.hq,dot_symm O,dot_zero]; omega
  let z := fun x => ((B:Int)-f x).toNat
  have value (x : Site) : (z x:Int) = B-f x := Int.toNat_of_nonneg (Int.sub_nonneg_of_le (small x))
  refine ⟨z,?_,?_⟩
  · intro x i j
    change z (moveBy p q (i,j) x) = z x
    unfold z; rw [af,dot_symm O,dot_zero,Int.add_zero]
  · intro x
    have := phase.residual x
    have := value x; have := value (E x); have := value (W x)
    have := value (N x); have := value (S x)
    simp only [res,incoming] at *
    omega

theorem Setting.point (u : Setting b p q D d) (single : ∀ v, Linked b p q v → v = O) :
    FortRepresentative b p q := by
  have bound (w : Site) (lw : Linked b p q w) : dot w (1,0) ≤ 0 := by
    rw [single w lw,dot_symm,dot_zero]; exact Int.le_refl _
  obtain ⟨f,c,af,phase,rec'⟩ := u.zero_phase (by decide : (1,0) ≠ O) bound
  obtain ⟨z,az,hz⟩ := flat_rep af phase
  refine ⟨c,z,az,hz,phase.stable,?_⟩
  rw [← passesForts_iff_activates phase.per u.hp u.hq,passesForts_iff_normals phase.per u.hp u.hq]
  intro n hn half
  obtain ⟨m,hm,fr⟩ := recurrent_front phase.stable rec' phase.per u.hp u.hq hn half
  have pol : Polar c m := flat_polar af phase (fun w h => by simp [single w h,liftSlope,dot,O])
  exact pol m (norm_pos hm) fr

end Arena.Slope
