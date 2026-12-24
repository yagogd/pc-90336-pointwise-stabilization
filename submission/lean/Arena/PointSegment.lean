import Arena.PointPolygon

/-!
The two opposite faces of a segment. Both orientations of the face test
are explicit. A single phase is shared by the two longitudinal tests at
each endpoint, including an endpoint of zero slope.
-/
namespace Arena.Point

open Arena.Slope

def backFace (f : Face) : Face where
  p := f.p
  q := f.q
  hp := f.hp
  hq := f.hq
  t := neg f.t
  s := neg f.s
  orientation := by simpa only [determinant,neg,Int.neg_mul_neg] using f.orientation
  m := f.m
  nonneg := f.nonneg
  lo := -f.hi
  hi := -f.lo
  proper := by have := f.proper; omega

def segSlope (f : Face) (hi : Bool) : Site := times (EndRate f hi) (Slope.normal f.t)

structure SegmentTests (b : Field) (D : Nat) (f : Face) : Prop where
  zero : f.m = 0
  front : Checked b D f
  back : Checked b D (backFace f)
  ends : ∀ hi, ∃ a, Affine f.p f.q (segSlope f hi) a ∧
    SidePremise b a f.axisZ (faceAxis f hi)

variable {b : Field} {f : Face} {p q D R : Nat} {hi : Bool}
    {x y u v w t s : Site} {a : Signed}

theorem back_involution (f : Face) : backFace (backFace f) = f := by
  cases f
  simp [backFace,neg]

theorem back_period (f : Face) : (backFace f).T = neg f.T := by
  simp [Alt.Face.T,backFace,lattice,neg,Int.neg_mul]

theorem back_axis (f : Face) : (backFace f).axisZ = neg f.axisZ := by
  simp [Alt.Face.axisZ,Alt.Face.indexZ,backFace,liftSlope,turn,neg,Int.neg_mul]

theorem back_rate (f : Face) (hi : Bool) :
    EndRate (backFace f) hi = -EndRate f (!hi) := by
  cases hi <;> rfl

theorem back_slope (f : Face) (hi : Bool) :
    segSlope (backFace f) hi = segSlope f (!hi) := by
  rw [segSlope,back_rate,segSlope]
  simp [backFace,Slope.normal,times,neg,Int.neg_mul,Int.mul_neg]

theorem back_transverse (f : Face) (hi : Bool) :
    faceAxis (backFace f) hi = faceAxis f (!hi) := by
  rw [faceAxis,faceAxis,orient_flip]
  simp [backFace,liftSlope,Slope.normal,times,neg,Int.neg_mul,Int.mul_neg]

theorem side_axis_pos (f : Face) : 0 < dot f.axisZ f.T := by
  rw [Alt.Face.axisZ,Alt.Face.T,lift_lattice,f.indexZ_t,Int.mul_one]
  exact f.area_pos

theorem SidePremise.reverse (h : SidePremise b a x y) : SidePremise b a (neg x) y := by
  obtain ⟨det,lower,c,p,q,phase,g⟩ := h
  refine ⟨neg_swap det,lower,c,p,q,phase,?_⟩
  rcases g with left|⟨u,pos,pol,one,two,co⟩
  · exact .inl left
  · refine .inr ⟨u,pos,pol,two,?_,co⟩
    rw [show neg (neg x) = x by simp [neg]]
    exact one

theorem SegmentTests.reverse (h : SegmentTests b D f) : SegmentTests b D (backFace f) := by
  refine ⟨h.zero,h.back,by rw [back_involution]; exact h.front,?_⟩
  intro hi
  obtain ⟨a,af,pre⟩ := h.ends (!hi)
  rw [back_slope,back_axis,back_transverse]
  exact ⟨a,af,pre.reverse⟩

theorem segSlope_at (f : Face) (hi : Bool) (x : Site) :
    dot (segSlope f hi) x = EndRate f hi * determinant f.t x := by
  rw [segSlope,dot_left,normal_dot]

theorem segSlope_rim (zero : f.m = 0) (hi : Bool) : Rim f hi (segSlope f hi) := by
  constructor
  · rw [segSlope,dot_left,normal_orthogonal,Int.mul_zero,zero]
  · rw [segSlope_at,f.orientation,Int.mul_one]

theorem segSlope_unique (zero : f.m = 0) (r : Rim f hi v) : v = segSlope f hi :=
  r.unique (segSlope_rim zero hi)

theorem SegmentTests.wing (h : SegmentTests b D f) (small : radius (segSlope f hi) ≤ R) :
    ∃ w : Wing b D R f hi, w.other = backFace f ∧ w.zone = Side (faceAxis f hi) := by
  obtain ⟨a,af,pre⟩ := h.ends hi
  have r := segSlope_rim h.zero hi
  have r' : dot (segSlope f hi) (backFace f).t = (backFace f).m := by
    have e : dot (segSlope f hi) (backFace f).t = -dot (segSlope f hi) f.t := by
      simp only [dot,backFace,neg,Int.mul_neg]
      omega
    rw [e,r.1]
    change -f.m = f.m
    rw [h.zero,Int.neg_zero]
  let w : Wing b D R f hi := {
    other := backFace f
    v := segSlope f hi
    g := a
    X := f.axisZ
    Y := faceAxis f hi
    straight := true
    aff := af
    along := r.1
    rate := r.2
    speed := vertex_speed f small
    det := pre.1
    tangent := side_axis_pos f
    across := faceAxis_null _ _
    sign := faceAxis_sign _ _
    xp := rfl
    yq := rfl
    along' := r'
    second := back_period f
    lower := pre.2.1
    decay := pre.decline D
  }
  exact ⟨w,rfl,rfl⟩

theorem SegmentTests.entry (h : SegmentTests b D f) (per : Axial b f.p f.q)
    (bound : ∀ hi, radius (segSlope f hi) ≤ R) :
    ∃ e : Entry b D R, e.face = f ∧
      ∀ hi, (e.wing hi).other = backFace f ∧ (e.wing hi).zone = Side (faceAxis f hi) := by
  obtain ⟨w,ok⟩ := Classical.axiomOfChoice (fun hi => h.wing (bound hi))
  obtain ⟨c,no⟩ := h.front
  exact ⟨⟨f,w,per,c,no⟩,rfl,ok⟩

theorem SegmentTests.covers (h : SegmentTests b D f) (per : Axial b f.p f.q)
    (bound : ∀ hi, radius (segSlope f hi) ≤ R) :
    ∃ L : List (Entry b D R), Covers L := by
  obtain ⟨e,front,ef⟩ := h.entry per bound
  obtain ⟨d,back,df⟩ := h.reverse.entry per (R:=R)
    (fun hi => by rw [back_slope]; exact bound _)
  refine ⟨[e,d],?_,?_⟩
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

theorem SegmentTests.regular (h : SegmentTests b D f) (per : Axial b f.p f.q)
    (bound : ∀ hi, radius (segSlope f hi) ≤ R) : ∃ C, RegularGrowth b D R C := by
  obtain ⟨_,cover⟩ := h.covers per bound
  exact cover.regular

end Arena.Point
