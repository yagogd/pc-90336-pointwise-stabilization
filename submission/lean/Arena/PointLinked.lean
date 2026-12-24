import Arena.PointSegment
import Arena.PointSelection
import Arena.TiltStrict

/-!
Interface to the linked-increment construction. At a proper point of a
face the support ray is unique. The adjacent endpoint supplies the guide
for each double test, also if the height of the face is zero.
-/
namespace Arena.Point

open Arena.Slope

variable {b : Field} {V : List Site} {f g : Face} {p q R : Nat} {hi : Bool}
    {x y u v w t s : Site} {k : Int} {a : Signed}

def bandIndex (f : Face) (hi : Bool) : Site := if hi then f.t else neg f.t

theorem bandIndex_det (f : Face) (hi : Bool) (x : Site) :
    determinant (bandIndex f hi) x = orient hi * determinant f.t x := by
  cases hi <;> simp [bandIndex,orient,determinant,neg,Int.neg_mul] <;> omega

theorem bandIndex_normal (f : Face) (hi : Bool) :
    Slope.normal (bandIndex f hi) = times (orient hi) (Slope.normal f.t) := by
  cases hi <;> simp [bandIndex,orient,Slope.normal,times,neg]

theorem bandIndex_back (f : Face) (hi : Bool) :
    bandIndex (backFace f) (!hi) = bandIndex f hi := by
  cases hi <;> simp [backFace,bandIndex,neg]

theorem face_aligned (f : Face) (hi : Bool) :
    Aligned f.p f.q (bandIndex f hi) (faceAxis f hi) := by
  apply aligned_of_slope f.hp f.hq (k:=1) (by decide) f.area_pos
  intro i
  have full : dot (fullSlope f.p f.q (faceAxis f hi)) i =
      dot (faceAxis f hi) (lattice f.p f.q i) := by
    simp only [dot,fullSlope,lattice]
    grind
  rw [Int.one_mul,full,faceAxis_period,bandIndex_det]

theorem Rim.slope (h : Rim f hi v) (zero : f.m = 0) (i : Site) :
    dot v i = (orient hi * EndRate f hi) * determinant (bandIndex f hi) i := by
  rw [det_expand f.orientation v i,h.1,zero,Int.mul_zero,Int.zero_add,h.2,bandIndex_det,
    orient_pair,Int.mul_comm]

theorem Rim.lowCap (h : Rim f hi v) (zero : f.m = 0)
    (pos : if hi then 0 < f.hi else f.lo < 0) (a : Signed) (af : Affine f.p f.q v a) :
    LowCap f.p f.q (bandIndex f hi) a := by
  have nonneg : 0 ≤ orient hi * EndRate f hi := by
    cases hi <;> simp [orient,EndRate] at pos ⊢ <;> omega
  apply low_cap f.hp f.hq af (k:=1) (by decide) nonneg
  intro i
  rw [Int.one_mul,h.slope zero]

theorem Rim.difference (h : Rim f hi v) (other : Rim f (!hi) w) (i : Site) :
    dot v i - dot w i = (f.hi-f.lo)*(orient hi*determinant f.t i) := by
  rw [det_expand f.orientation v i,det_expand f.orientation w i,h.1,other.1,h.2,other.2]
  cases hi <;> simp [orient,EndRate] <;> grind

theorem Facet.guide (h : Facet V f) (r : Rim f hi v) (hb : Stable b)
    (mem : ∀ w, w ∈ V ↔ Linked b f.p f.q w) (a : Signed) (af : Affine f.p f.q v a) :
    Guide b a (faceAxis f hi) := by
  obtain ⟨w,hw,rev⟩ := h.ends (!hi)
  obtain ⟨g,ag,loc⟩ := ((mem w).mp hw).accessible hb
  apply affine_guide f.hp f.hq af ag loc (k:=1) (by decide) (m:=f.hi-f.lo)
    (by have := f.proper; omega)
  intro x
  change 1 * _ = _ * dot _ _
  rw [Int.one_mul,lift_pairing,lift_pairing,r.difference rev,faceAxis_eval]

theorem Vertex.guides (h : Vertex V f g v hi) (hb : Stable b)
    (mem : ∀ w, w ∈ V ↔ Linked b f.p f.q w) :
    (∀ a, Affine f.p f.q v a → Guide b a (faceAxis g (!hi))) ∧
    (∀ a, Affine f.p f.q v a → Guide b a (faceAxis f hi)) := by
  refine ⟨?_,h.first.guide h.rim hb mem⟩
  have alt : ∀ w, w ∈ V ↔ Linked b g.p g.q w := by rw [h.grid.1,h.grid.2]; exact mem
  intro a af
  exact h.second.guide h.rim' hb alt a (by rw [h.grid.1,h.grid.2]; exact af)

theorem Rim.form (h : Rim f hi w) (touch : dot v f.t = k*f.m) (i : Site) :
    dot v i - k*dot w i = determinant f.t i * (dot v f.s - k*EndRate f hi) := by
  rw [det_expand f.orientation v i,det_expand f.orientation w i,touch,h.1,h.2]
  grind

theorem Facet.anchor (h : Facet V f)
    (mem : ∀ w, w ∈ V ↔ Linked b f.p f.q w)
    (touch : dot v f.t = k*f.m) (lo : k*f.lo ≤ dot v f.s) (up : dot v f.s ≤ k*f.hi) :
    Anchor b f.p f.q v k := by
  intro i
  by_cases pos : 0 ≤ determinant f.t i
  · obtain ⟨w,hw,r⟩ := h.ends true
    have e : dot v i - k*dot w i ≤ 0 := by
      rw [r.form touch]
      exact Int.mul_nonpos_of_nonneg_of_nonpos pos (show dot v f.s - k*f.hi ≤ 0 by omega)
    exact ⟨w,(mem _).mp hw,by omega⟩
  · obtain ⟨w,hw,r⟩ := h.ends false
    have e : dot v i - k*dot w i ≤ 0 := by
      rw [r.form touch]
      rw [Int.mul_comm]
      exact Int.mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ dot v f.s - k*f.lo by omega) (by omega)
    exact ⟨w,(mem _).mp hw,by omega⟩

theorem Facet.exposed (h : Facet V f) (plane : HasPlane V)
    (mem : ∀ w, w ∈ V ↔ Linked b f.p f.q w)
    (hk : 0 < k) (touch : dot v f.t = k*f.m)
    (lo : k*f.lo < dot v f.s) (up : dot v f.s < k*f.hi) :
    Exposed b f.p f.q v k f.t := by
  refine ⟨hk,h.anchor mem touch (Int.le_of_lt lo) (Int.le_of_lt up),?_,?_⟩
  · intro w link
    rw [touch]
    exact Int.mul_le_mul_of_nonneg_left (h.top _ ((mem _).mpr link)) (Int.le_of_lt hk)
  intro i ne sits
  obtain ⟨x,hx,l⟩ := h.ends false
  obtain ⟨y,hy,r⟩ := h.ends true
  have zero : determinant f.t i = 0 := by
    have lower := sits x ((mem _).mp hx)
    have upper := sits y ((mem _).mp hy)
    have left := l.form touch i
    have right := r.form touch i
    by_cases plus : 0 < determinant f.t i
    · have e := Int.mul_pos plus (show 0 < -(dot v f.s - k*EndRate f true) by
        change 0 < -(dot v f.s - k*f.hi); omega)
      rw [Int.mul_neg] at e
      omega
    by_cases minus : determinant f.t i < 0
    · have e := Int.mul_pos (show 0 < -determinant f.t i by omega)
          (show 0 < dot v f.s - k*EndRate f false by change 0 < dot v f.s - k*f.lo; omega)
      rw [Int.neg_mul] at e
      omega
    omega
  let j := determinant i f.s
  have eq : i = times j f.t := by
    have e := Frame.expand (p:=f.p) (q:=f.q) (t:=f.t) (s:=f.s)
      ⟨f.hp,f.hq,f.orientation⟩ i
    rw [zero,times_zero,shift_O] at e
    exact e.symm
  have nj : j ≠ 0 := by
    intro e
    rw [e,times_zero] at eq
    exact ne eq
  have nt : f.t ≠ O := by
    intro e
    have g := f.orientation
    simp [e,determinant,O] at g
  obtain ⟨w,hw,strict⟩ := plane.strict (h.maximal hx l) nt
  rw [l.1] at strict
  have better := Int.mul_lt_mul_of_pos_left strict hk
  rw [← touch] at better
  have cmp := sits w ((mem _).mp hw)
  rw [eq,dot_times,dot_times,← Int.mul_assoc,Int.mul_comm k j,Int.mul_assoc] at cmp
  refine ⟨j,?_,eq⟩
  apply Int.lt_of_not_ge
  intro low
  have e := Int.mul_lt_mul_of_pos_left better (show 0 < -j by omega)
  rw [Int.neg_mul,Int.neg_mul] at e
  omega

end Arena.Point
