import Arena.PointPolarity
import Arena.AltSolveTest

/-!
From the extrema and the exclusion of total offers to the *actual* finite
corner and side tests. No choice of a separate phase for either axis.
-/
namespace Arena.Point

open Arena.Slope

variable {b c : Field} {V : List Site} {f g : Face} {p q D : Nat} {hi : Bool}
    {i v w t s : Site} {k : Int} {a d : Signed}

theorem band_frame (f : Face) (hi : Bool) :
    Frame f.p f.q (bandIndex f hi) (times (orient hi) f.s) := by
  refine ⟨f.hp,f.hq,?_⟩
  rw [bandIndex_det,← normal_dot,dot_times,normal_dot,orient_twice,f.orientation]

theorem Rim.start_band (h : Rim f hi v) (u : Setting b f.p f.q D d)
    (zero : f.m = 0)
    (top : TopRate b f.p f.q (bandIndex f hi) (orient hi * EndRate f hi) 1) :
    ∃ a, BandPhase b f.p f.q v (bandIndex f hi) a := by
  rw [h.increment zero]
  exact top.integer_band (band_frame f hi) u.stable u.per u.grad (Int.one_mul _).symm

theorem Vertex.pair_swap (h : Vertex V f g v hi) (per : Axial b f.p f.q)
    (pass : Alt.pairOK b g f v (!hi) = true) : Alt.pairOK b f g v hi = true := by
  have p' : Axial b g.p g.q := by rw [h.grid.1,h.grid.2]; exact per
  rw [Alt.pairOK_iff p',Bool.not_not,h.grid.1,h.grid.2] at pass
  rw [Alt.pairOK_iff per]
  by_cases e : v = O
  · rw [ite_eq_left e] at pass ⊢
    obtain ⟨a,c,af,phase,polar⟩ := pass
    exact ⟨a,c,af,phase,fun x hx hy => polar x hy hx⟩
  · rw [ite_eq_right e] at pass ⊢
    obtain ⟨dy,dx,y,x,a,c,z,af,phase,dir,yo,xo⟩ := pass
    exact ⟨dx,dy,x,y,a,c,z,af,phase,dir.swap,xo,yo⟩

theorem Vertex.pair_of_zero (h : Vertex V f g v hi) (u : Setting b f.p f.q D d)
    (mem : ∀ w, w ∈ V ↔ Linked b f.p f.q w) (eq : v = O) :
    Alt.pairOK b f g v hi = true := by
  subst v
  have cut (w : Site) (lw : Linked b f.p f.q w) : dot w f.t ≤ 0 := by
    have := (h.first.maximal h.mem h.rim).2 w ((mem _).mpr lw)
    rwa [dot_symm O,dot_zero] at this
  obtain ⟨a,c,af,phase,rec'⟩ := u.zero_phase (face_t_ne f) cut
  have weak : WeakCone c (faceAxis g (!hi)) (faceAxis f hi) := by
    intro x hx hy
    apply flat_polar af phase
    intro w lw
    have := h.outer x ⟨hx,hy⟩ w ((mem _).mpr lw)
    simpa [liftSlope,dot,O] using this
  rw [Alt.pairOK_iff u.per,ite_eq_left rfl]
  exact ⟨a,c,af,phase,weak.strong h.det phase rec'⟩

theorem Vertex.pair_of_double (h : Vertex V f g v hi) (u : Setting b f.p f.q D d)
    (mem : ∀ w, w ∈ V ↔ Linked b f.p f.q w) (ne : v ≠ O)
    (okf : f.doubleTest b hi = true) (okg : g.doubleTest b (!hi) = true)
    (blockf : Block b f.p f.q (DiskPhase b f.p f.q v) (faceAxis g (!hi)) (faceAxis f hi) true)
    (blockg : Block b f.p f.q (DiskPhase b f.p f.q v) (faceAxis f hi) (faceAxis g (!hi)) true) :
    Alt.pairOK b f g v hi = true := by
  obtain ⟨gx,gy⟩ := h.guides u.stable mem
  have start := ((mem _).mp h.mem).accessible u.stable
  obtain ⟨a,c,z,ha,phase,_,dir,ox,oy⟩ := select_disk f.hp f.hq u.per u.grad start h.det gx gy
    (h.double_directions u mem) blockf blockg
  rw [Alt.pairOK_iff u.per,ite_eq_right ne]
  exact ⟨true,true,okf,okg,a,c,z,ha.1,phase,dir,ox,oy⟩

theorem Vertex.pair_of_simple (h : Vertex V f g v hi) (u : Setting b f.p f.q D d)
    (mem : ∀ w, w ∈ V ↔ Linked b f.p f.q w) (ne : v ≠ O)
    (zero : f.m = 0) (pos : if hi then 0 < f.hi else f.lo < 0)
    (top : TopRate b f.p f.q (bandIndex f hi) (orient hi * EndRate f hi) 1)
    (okg : g.doubleTest b (!hi) = true)
    (blockf : Block b f.p f.q (BandPhase b f.p f.q v (bandIndex f hi))
      (faceAxis g (!hi)) (faceAxis f hi) false)
    (blockg : Block b f.p f.q (BandPhase b f.p f.q v (bandIndex f hi))
      (faceAxis f hi) (faceAxis g (!hi)) true) : Alt.pairOK b f g v hi = true := by
  obtain ⟨a,c,z,ha,phase,_,dir,ox,oy⟩ := select_band f.hp f.hq u.per u.grad
    (h.rim.start_band u zero top) h.det (face_aligned f hi) (h.rim.lowCap zero pos)
    (h.simple_directions u mem zero pos top) blockf blockg
  rw [Alt.pairOK_iff u.per,ite_eq_right ne]
  exact ⟨false,true,(Alt.axisOK_simple ..).mpr ⟨zero,pos⟩,okg,a,c,z,ha.1,phase,dir,ox,oy⟩

theorem Rim.side_of_band (h : Rim f hi v) (u : Setting b f.p f.q D d)
    (lv : Linked b f.p f.q v)
    (line : ∀ w, Linked b f.p f.q w → dot w f.t = 0)
    (zero : f.m = 0) (pos : if hi then 0 < f.hi else f.lo < 0)
    (top : TopRate b f.p f.q (bandIndex f hi) (orient hi * EndRate f hi) 1)
    (bx : Block b f.p f.q (BandPhase b f.p f.q v (bandIndex f hi)) f.axisZ (faceAxis f hi) false)
    (bn : Block b f.p f.q (BandPhase b f.p f.q v (bandIndex f hi))
      (neg f.axisZ) (faceAxis f hi) false) : Alt.sideOK b f hi = true := by
  have ne : v ≠ O := by
    intro e
    have ht := h.2
    rw [e,dot_symm,dot_zero] at ht
    cases hi <;> simp [EndRate] at ht pos <;> omega
  obtain ⟨a,c,z,ha,phase,_,up,pol,ox,on'⟩ := select_segment f.hp f.hq u.per u.grad
    (h.start_band u zero top) (face_aligned f hi) (h.lowCap zero pos)
    (h.segment_directions u lv line zero pos top) bx bn
  rw [Alt.sideOK_iff u.per,← segSlope_unique zero h,ite_eq_right ne]
  exact ⟨a,c,z,ha.1,phase,up,pol,ox,on'⟩

end Arena.Point
