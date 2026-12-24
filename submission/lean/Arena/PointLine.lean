import Arena.PointScan

/-!
Production of a bounded segment from a finite family on a line.
The list may omit other attainable slopes on that line, as long as
the endpoints and zero are included.
-/
namespace Arena.Point

open Arena.Slope

variable {V : List Site} {f : Face} {p q R : Nat} {hi : Bool}
    {x y u v w t s : Site} {k : Int}

theorem Segment.of_face (grid : OnGrid p q f) (small : radius f.s ≤ radius f.t+1)
    (zero : f.m = 0) (lo : f.lo ≤ 0) (up : 0 ≤ f.hi)
    (bound : ∀ hi, radius (segSlope f hi) ≤ R) : Segment p q R f := by
  refine ⟨grid,?_,small,zero,lo,up,bound⟩
  have large : ∃ hi, EndRate f hi ≠ 0 := by
    by_cases h : f.hi = 0
    · exact ⟨false,show f.lo ≠ 0 by have := f.proper; omega⟩
    · exact ⟨true,h⟩
  obtain ⟨i,nz⟩ := large
  have big := Nat.mul_le_mul_right (radius f.t) (show 1 ≤ (EndRate f i).natAbs by omega)
  have cut := bound i
  rw [segSlope,times_size,normal_size] at cut
  rw [Nat.one_mul] at big
  exact Nat.le_trans big cut

theorem Facet.segment (h : Facet V f) (grid : OnGrid p q f)
    (small : radius f.s ≤ radius f.t+1) (zero : f.m = 0) (base : O ∈ V)
    (bound : BoundedList V R) : Segment p q R f := by
  have range := h.range O base (by rw [dot_symm,dot_zero,zero])
  rw [dot_symm O,dot_zero] at range
  refine Segment.of_face grid small zero range.1 range.2 ?_
  intro hi
  obtain ⟨v,hv,r⟩ := h.ends hi
  rw [← segSlope_unique zero r]
  exact bound _ hv

theorem line_extrema (hp : 0 < p) (hq : 0 < q)
    (un : determinant t s = 1) (short : radius s ≤ radius t + 1)
    (base : O ∈ V) (ne : ∃ w ∈ V, w ≠ O)
    (line : ∀ v ∈ V, dot v t = 0) (bound : BoundedList V R) :
    ∃ f, Segment p q R f ∧ Facet V f ∧ f.t = t ∧ f.s = s ∧
      ∀ hi, segSlope f hi ∈ V := by
  obtain ⟨w,hw,nw⟩ := ne
  have top : MaxAt V O t := by
    refine ⟨base,?_⟩
    intro x hx
    rw [line x hx,line O base]
    exact Int.le_refl _
  have eq : dot w t = dot O t := (line w hw).trans (line O base).symm
  obtain ⟨f,facet,grid,tg,sg,mg⟩ := facet_of_tie base top hw eq (Ne.symm nw) un hp hq
  have zero := mg.trans (line _ base)
  have small : radius f.s ≤ radius f.t + 1 := by rw [tg,sg]; exact short
  refine ⟨f,facet.segment grid small zero base bound,facet,tg,sg,?_⟩
  intro hi
  obtain ⟨v,hv,r⟩ := facet.ends hi
  rwa [← segSlope_unique zero r]

theorem line_plane_split (hp : 0 < p) (hq : 0 < q) (base : O ∈ V)
    (ne : ∃ w ∈ V, w ≠ O) (bound : BoundedList V R) :
    HasPlane V ∨ ∃ f, Segment p q R f ∧ Facet V f ∧
      (∀ v ∈ V, dot v f.t = 0) ∧ ∀ hi, segSlope f hi ∈ V := by
  by_cases full : HasPlane V
  · exact .inl full
  obtain ⟨w,hw,nw⟩ := ne
  obtain ⟨t,s,a,pos,e,un,_,short⟩ := primitive_normal nw
  have line (v : Site) (hv : v ∈ V) : dot v t = 0 := by
    have d : determinant v w = 0 := Classical.byContradiction
      (fun bad => full ⟨base,v,hv,w,hw,bad⟩)
    have id : determinant v w = a * dot v t := by
      rw [e]
      simp only [determinant,times,Slope.normal,dot]
      grind
    exact (Int.mul_eq_zero.mp (id.symm.trans d)).resolve_left (Int.ne_of_gt pos)
  obtain ⟨f,seg,facet,tg,_,endpts⟩ := line_extrema hp hq un short base ⟨w,hw,nw⟩ line bound
  exact .inr ⟨f,seg,facet,by rw [tg]; exact line,endpts⟩

theorem Segment.bound_rate (h : Segment p q R f) :
    f.lo.natAbs ≤ R ∧ f.hi.natAbs ≤ R := by
  have pos : 1 ≤ radius f.t := by
    have := f.orientation
    by_cases e : f.t = O
    · simp [e,determinant,O] at this
    · have : f.t.1 ≠ 0 ∨ f.t.2 ≠ 0 := by
        apply Classical.byContradiction
        intro no
        exact e (Prod.ext (by change f.t.1 = 0; omega) (by change f.t.2 = 0; omega))
      unfold radius
      omega
  have get (hi : Bool) : (EndRate f hi).natAbs ≤ R := by
    have small := h.bound hi
    rw [segSlope,times_size,normal_size] at small
    have big := Nat.mul_le_mul_left (EndRate f hi).natAbs pos
    rw [Nat.mul_one] at big
    exact Nat.le_trans big small
  exact ⟨get false,get true⟩

end Arena.Point
