import Arena.PointNecessary

/-!
The endpoint of a segment of band slopes may be zero even when one has
no description of the full set of collinear linked increments. For the
polar condition it is enough to bound the mates of a flat phase.
-/
namespace Arena.Point

open Arena.Slope

variable {b c : Field} {V : List Site} {f g : Face} {p q D : Nat} {hi : Bool}
    {i v w t s : Site} {k : Int} {a d : Signed}

theorem physical_polar_of_mates (af : Affine p q v a) (phase : PhaseData b c p q a)
    (bound : ∀ w, Mate b p q a w → dot (liftSlope p q w) i ≤ dot (liftSlope p q v) i) :
    Polar c i := by
  have cmp (w : Site) (mw : Mate b p q a w) : dot w (liftSlope p q i) ≤ dot v (liftSlope p q i) := by
    rw [← lift_pairing,← lift_pairing]; exact bound _ mw
  have pol := polar_of_mates af phase cmp
  intro n pos
  apply pol
  change 0 < dot n (lattice p q (liftSlope p q i))
  have eq : dot n (lattice p q (liftSlope p q i)) = (p:Int)*q*projection n i := by
    simp only [lattice,projection,liftSlope,dot]; grind
  have := phase.hp; have := phase.hq
  rw [eq]; exact Int.mul_pos (Int.mul_pos (by omega) (by omega)) pos

theorem Rim.side_of_zero (h : Rim f hi O) (u : Setting b f.p f.q D d)
    (line : ∀ w, Linked b f.p f.q w → dot w f.t = 0)
    (zero : f.m = 0)
    (top : TopRate b f.p f.q (bandIndex f hi) (orient hi * EndRate f hi) 1) :
    Alt.sideOK b f hi = true := by
  obtain ⟨a,c,af,phase,rec'⟩ := u.zero_phase (face_t_ne f)
    (fun w lw => Int.le_of_eq (line w lw))
  have ha : BandPhase b f.p f.q O (bandIndex f hi) a :=
    ⟨af,band_flat f.hp f.hq _ af phase.good⟩
  have weak : WeakSide c (faceAxis f hi) := by
    intro x hx
    apply physical_polar_of_mates af phase
    intro w mw
    have link : Linked b f.p f.q w := by
      obtain ⟨l,pl,vl,la,m⟩ := mw
      exact flat_link f.hp f.hq pl vl ⟨a,af,la⟩ m
    have le := h.mate_bound zero top ha mw ((line _ link).trans (line O .start).symm)
    rw [dot_times,dot_symm O,dot_zero] at le
    have dir : 0 ≤ dot (Slope.normal (bandIndex f hi)) (liftSlope f.p f.q x) := by
      rw [bandIndex_normal,← lift_pairing]
      exact hx
    rw [lift_pairing,lift_pairing,dot_symm O,dot_zero,face_increment f hi (line _ link),dot_left]
    rw [Int.mul_comm]
    exact Int.mul_nonpos_of_nonneg_of_nonpos dir le
  rw [Alt.sideOK_iff u.per,← segSlope_unique zero h,ite_eq_left rfl]
  exact ⟨a,c,af,phase,weak.strong (axis_independent f hi (side_axis_pos f)) phase rec'⟩

end Arena.Point
