import Arena.PointPerturb

/-!
Directions for two double tests, one simple test at a polygon vertex,
and a pair of opposed simple tests at a segment endpoint.
-/
namespace Arena.Point

open Arena.Slope

variable {b c : Field} {V : List Site} {f g : Face} {p q D : Nat} {hi : Bool}
    {i v w t s : Site} {k : Int} {a d : Signed}

theorem Vertex.double_directions (h : Vertex V f g v hi) (u : Setting b f.p f.q D d)
    (mem : ∀ w, w ∈ V ↔ Linked b f.p f.q w) :
    Directions b f.p f.q (DiskPhase b f.p f.q v)
      (faceAxis g (!hi)) (faceAxis f hi) true true := by
  intro a c ha phase _
  have lv := (mem v).mp h.mem
  obtain ⟨i,ne,normal⟩ := lv.normal_exists u ha.1 ha.2 (face_t_ne f)
    (fun w lw => (h.first.maximal h.mem h.rim).2 w ((mem _).mpr lw))
  have signs := h.normals i ⟨h.mem,fun w hw => normal w (.inl ((mem _).mp hw))⟩
  exact ⟨_,lattice_ne f.hp f.hq ne,signs.1,signs.2,normal.polar ha.1 phase,
    fun e => by contradiction,fun e => by contradiction⟩

/-- At a positive endpoint a supporting normal either points into the open
side, or can be tilted towards it. The resulting direction supports all
linked increments satisfying the endpoint inequality on the tangent line. -/
theorem Rim.band_direction (h : Rim f hi v) (u : Setting b f.p f.q D d)
    (lv : Linked b f.p f.q v)
    (sup : ∀ w, Linked b f.p f.q w → dot w f.t ≤ dot v f.t)
    (zero : f.m = 0) (pos : if hi then 0 < f.hi else f.lo < 0)
    (top : TopRate b f.p f.q (bandIndex f hi) (orient hi * EndRate f hi) 1)
    (ha : BandPhase b f.p f.q v (bandIndex f hi) a)
    (phase : PhaseData b c f.p f.q a) :
    ∃ i, 0 < dot (faceAxis f hi) (lattice f.p f.q i) ∧ Polar c (lattice f.p f.q i) ∧
      ∀ w, Linked b f.p f.q w →
        (dot w f.t = dot v f.t → 0 ≤ orient hi * (dot v f.s - dot w f.s)) →
        dot w i ≤ dot v i := by
  obtain ⟨i,ne,hN⟩ := lv.normal_exists u ha.1 ha.2.local (face_t_ne f) sup
  have positive : 0 < orient hi * EndRate f hi := by
    cases hi <;> simp [orient,EndRate] at pos ⊢ <;> omega
  have d0 : 0 ≤ orient hi * determinant f.t i := by
    have le := hN O (.inl .start)
    rw [dot_symm O,dot_zero,h.slope zero,bandIndex_det] at le
    apply Int.le_of_mul_le_mul_left _ positive
    rw [Int.mul_zero]; exact le
  by_cases up : 0 < orient hi * determinant f.t i
  · exact ⟨i,by rw [faceAxis_period]; exact Int.mul_pos f.area_pos up,
      hN.polar ha.1 phase,fun w lw _ => hN w (.inl lw)⟩
  have tang : determinant f.t i = 0 := by
    have eq : orient hi * determinant f.t i = 0 := by omega
    cases hi <;> simp [orient] at eq <;> exact eq
  let s := times (orient hi) f.s
  obtain ⟨B,hB⟩ := perturb_support u ha.1 hN s
  let j := shift (times B i) s
  have step : orient hi * determinant f.t j = 1 := by
    rw [← normal_dot]
    simp only [j,s,dot_shift,dot_times,normal_dot,tang,f.orientation,Int.mul_zero,
      Int.zero_add,orient_twice]
  refine ⟨j,by rw [faceAxis_period,step,Int.mul_one]; exact f.area_pos,?_,?_⟩
  · apply polar_of_mates ha.1 phase
    intro w mw
    exact hB w (.inr mw) (fun tie => h.mate_bound zero top ha mw (face_tie f ne tang tie))
  · intro w lw ok
    apply hB w (.inl lw)
    intro tie
    have le := ok (face_tie f ne tang tie)
    rw [Int.mul_sub] at le
    rw [show s = _ from rfl,dot_times,dot_times]
    omega

theorem Vertex.simple_directions (h : Vertex V f g v hi) (u : Setting b f.p f.q D d)
    (mem : ∀ w, w ∈ V ↔ Linked b f.p f.q w)
    (zero : f.m = 0) (pos : if hi then 0 < f.hi else f.lo < 0)
    (top : TopRate b f.p f.q (bandIndex f hi) (orient hi * EndRate f hi) 1) :
    Directions b f.p f.q (BandPhase b f.p f.q v (bandIndex f hi))
      (faceAxis g (!hi)) (faceAxis f hi) false true := by
  intro a c ha phase _
  obtain ⟨i,up,pol,bound⟩ := h.rim.band_direction u ((mem _).mp h.mem)
    (fun w lw => (h.first.maximal h.mem h.rim).2 w ((mem _).mpr lw))
    zero pos top ha phase
  have mx : MaxAt V v i := ⟨h.mem,fun w hw =>
    bound w ((mem _).mp hw) (h.first.gap h.rim hw)⟩
  have ne : lattice f.p f.q i ≠ O := fun e => by rw [e,dot_zero] at up; omega
  exact ⟨_,ne,(h.normals i mx).1,Int.le_of_lt up,pol,fun _ => up,fun e => by contradiction⟩

theorem Rim.segment_directions (h : Rim f hi v) (u : Setting b f.p f.q D d)
    (lv : Linked b f.p f.q v)
    (line : ∀ w, Linked b f.p f.q w → dot w f.t = 0)
    (zero : f.m = 0) (pos : if hi then 0 < f.hi else f.lo < 0)
    (top : TopRate b f.p f.q (bandIndex f hi) (orient hi * EndRate f hi) 1) :
    ∀ a c, BandPhase b f.p f.q v (bandIndex f hi) a → PhaseData b c f.p f.q a → Recurrent c →
      ∃ x, 0 < projection (faceAxis f hi) x ∧ Polar c x := by
  intro a c ha phase _
  obtain ⟨i,up,pol,_⟩ := h.band_direction u lv
    (fun w lw => by rw [line w lw,line v lv]; exact Int.le_refl _)
    zero pos top ha phase
  exact ⟨_,up,pol⟩

end Arena.Point
