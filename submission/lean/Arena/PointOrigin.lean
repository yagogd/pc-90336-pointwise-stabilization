import Arena.PointNormalize

/-!
The endpoint of slope zero. Polarity of all full fronts on the cone
already excludes half-plane forts on the cone. The same proof applies to
a half-plane by first choosing an independent auxiliary coordinate.
-/
namespace Arena.Point

open Arena.Slope

variable {b c : Field} {f : Signed} {p q D : Nat} {n m x y z u X Y v w : Site}

def WeakCone (c : Field) (X Y : Site) : Prop :=
  ∀ u, 0 ≤ projection X u → 0 ≤ projection Y u → Polar c u

def WeakSide (c : Field) (Y : Site) : Prop :=
  ∀ u, 0 ≤ projection Y u → Polar c u

def Pointed (c : Field) : Prop :=
  ∀ n : Site, n ≠ O → FullFront c n → FullFront c (neg n) → False

theorem Polar.annihilate (pol : Polar c u) (one : FullFront c n)
    (two : FullFront c (neg n)) : projection n u = 0 := by
  have a : ¬ 0 < projection n u := fun h => pol n h one
  have d : ¬ 0 < projection (neg n) u := fun h => pol (neg n) h two
  rw [projection_neg] at d
  omega

theorem WeakCone.pointed (weak : WeakCone c X Y) (det : determinant X Y ≠ 0) :
    Pointed c := by
  intro m nm a d
  obtain ⟨u,xu,yu⟩ := axis_dir det
  obtain ⟨v,yv,xv⟩ := axis_dir (det_swap det)
  have nx : u ≠ O := by intro e; simp [e,projection,O] at xu
  have ny : v ≠ O := by intro e; simp [e,projection,O] at yv
  have pu := weak u (Int.le_of_lt xu) (Int.le_of_eq yu.symm)
  have pv := weak v (Int.le_of_eq xv.symm) (Int.le_of_lt yv)
  have := one_transverse det nx ny nm (pu.annihilate a d) (pv.annihilate a d)
    (Int.le_of_eq yu.symm) (Int.le_of_eq xv.symm)
  omega

theorem Pointed.strong (pointed : Pointed c) (phase : PhaseData b c p q f)
    (rec' : Recurrent c) (pol : Polar c u) : StrongPolar c u := by
  rintro n pos ⟨F,L,fort,low⟩
  have ne : n ≠ O := by intro e; simp [projection,e,O] at pos
  rcases front_alternative phase.stable rec' phase.per phase.hp phase.hq
      fort ne L low with h|⟨m,nm,a,d,_⟩
  · exact pol _ pos h
  · exact pointed m nm a d

theorem WeakCone.strong (weak : WeakCone c X Y) (det : determinant X Y ≠ 0)
    (phase : PhaseData b c p q f) (rec' : Recurrent c) : ConePolar c X Y :=
  fun _ x y => (weak.pointed det).strong phase rec' (weak _ x y)

theorem WeakSide.strong (weak : WeakSide c Y) (det : determinant X Y ≠ 0)
    (phase : PhaseData b c p q f) (rec' : Recurrent c) : SidePolar c Y := by
  have cone : WeakCone c X Y := fun _ _ y => weak _ y
  exact fun _ y => (cone.pointed det).strong phase rec' (weak _ y)

theorem zero_lower (hp : 0 < p) (hq : 0 < q)
    (af : Affine p q O f) (Z : Zones) : Lower Z f :=
  affine_lower hp hq af (fun x _ => by simp [liftSlope,dot,O])

theorem origin_corner (det : determinant X Y ≠ 0)
    (af : Affine p q O f) (phase : PhaseData b c p q f) (rec' : Recurrent c)
    (pol : WeakCone c X Y) (D : Nat) : CornerPremise b f X Y D :=
  ⟨det,zero_lower phase.hp phase.hq af _,c,p,q,phase,.inl (pol.strong det phase rec')⟩

theorem origin_side (det : determinant X Y ≠ 0)
    (af : Affine p q O f) (phase : PhaseData b c p q f) (rec' : Recurrent c)
    (pol : WeakSide c Y) : SidePremise b f X Y :=
  ⟨det,zero_lower phase.hp phase.hq af _,c,p,q,phase,.inl (pol.strong det phase rec')⟩

theorem zero_accessible (hb : Stable b) (p q : Nat) : Accessible b p q O :=
  ⟨fun _ => 0,fun _ _ => by simp [dot,O],(Physical.zero hb).local⟩

theorem zero_normalize (hb : Stable b) (hp : 0 < p) (hq : 0 < q)
    (per : Axial b p q) (bound : GradientBound b D)
    (exclude : ∀ f, Affine p q O f → Good b f → ¬ FreePhase b p q f) :
    ∃ f c, Affine p q O f ∧ PhaseData b c p q f ∧ Recurrent c := by
  obtain ⟨f,c,hf,data,rec'⟩ :=
    (normalize_disk hp hq per bound (zero_accessible hb p q)).recurrent
      (fun f hf => exclude f hf.1 hf.2.good)
  exact ⟨f,c,hf.1,data,rec'⟩

end Arena.Point
