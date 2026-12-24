import Arena.AltTraceFinish
import Arena.PinFan

/-! Convex-geometric classification of the zero-cost rays.
A proper two-dimensional hull has none, one supporting edge through
the origin, or the two edges meeting there. Edge frames need not be
chosen canonically. -/
namespace Arena.Alt.Trace
open Arena.Point Arena.Slope

def SmallFace (f : Face) := radius f.s ≤ radius f.t + 1

inductive FanRays (p q : Nat) (V : List Site) : Rays → Prop where
  | none (no : ∀ f, OnGrid p q f → SmallFace f → Facet V f → f.m ≠ 0) : FanRays p q V []
  | edge (f : Face) (grid : OnGrid p q f) (small : SmallFace f) (fa : Facet V f)
      (hm : f.m = 0) (lo : f.lo < 0) (hi : 0 < f.hi) :
      FanRays p q V [(f.T,faceAxis f true)]
  | corner (f g : Face) (grid : OnGrid p q f) (left : SmallFace f) (right : SmallFace g)
      (vert : Vertex V f g O false) :
      FanRays p q V [(f.T,faceAxis f true),(g.T,faceAxis g false)]

def NearVertex (p q : Nat) (V : List Site) (N : Nat) (x : Site) :=
  ∃ f g v hi, OnGrid p q f ∧ SmallFace f ∧ SmallFace g ∧ Vertex V f g v hi ∧
    Cone (faceAxis g (!hi)) (faceAxis f hi) N x

variable {V : List Site} {p q N : Nat} {f g e : Face} {rs : Rays}
    {v x : Site} {hi : Bool}

theorem dot_origin (x : Site) : dot O x = 0 := by rw [dot_symm,dot_zero]

theorem fan_exists (pl : HasPlane V) (p q : Nat) : ∃ rs, FanRays p q V rs := by
  by_cases ex : ∃ f, OnGrid p q f ∧ SmallFace f ∧ Facet V f ∧ f.m = 0
  · obtain ⟨f,grid,sm,fa,hm⟩ := ex
    have ran := fa.range O pl.1 ((dot_origin _).trans hm.symm)
    rw [dot_origin] at ran
    by_cases lo : f.lo = 0
    · have r : Point.Rim f false O := ⟨(dot_origin _).trans hm.symm,(dot_origin _).trans lo.symm⟩
      obtain ⟨g,fg,gr,tg,r',angle⟩ := fa.neighbor pl pl.1 r
      exact ⟨_,.corner f g grid sm tg ⟨gr,fa,fg,pl.1,r,r',angle⟩⟩
    by_cases up : f.hi = 0
    · have r : Point.Rim f true O := ⟨(dot_origin _).trans hm.symm,(dot_origin _).trans up.symm⟩
      obtain ⟨g,fg,gr,tg,r',angle⟩ := fa.neighbor pl pl.1 r
      have vert : Vertex V f g O true := ⟨gr,fa,fg,pl.1,r,r',angle⟩
      exact ⟨_,.corner g f ⟨gr.1.trans grid.1,gr.2.trans grid.2⟩ tg sm vert.swap⟩
    exact ⟨_,.edge f grid sm fa hm (by omega) (by omega)⟩
  exact ⟨_,.none fun f grid sm fa hm => ex ⟨f,grid,sm,fa,hm⟩⟩

theorem strict_t (pl : HasPlane V) (fa : Facet V f) (hm : f.m = 0) :
    ∃ v ∈ V, dot v f.t < 0 := by
  have mx : MaxAt V O f.t := ⟨pl.1,fun v hv => by rw [dot_origin,← hm]; exact fa.top _ hv⟩
  obtain ⟨v,hv,lt⟩ := pl.strict mx (face_t_ne f)
  exact ⟨v,hv,by rwa [dot_origin] at lt⟩

theorem same_t (pl : HasPlane V) (fa : Facet V f) (ga : Facet V g)
    (hf : f.m = 0) (hg : g.m = 0) (det : determinant f.t g.t = 0) : g.t = f.t := by
  let c := determinant g.t f.s
  have eq : g.t = times c f.t := by
    have h := Frame.expand (p:=f.p) (q:=f.q) (t:=f.t) (s:=f.s)
      ⟨f.hp,f.hq,f.orientation⟩ g.t
    rw [det,times_zero,shift_O] at h
    exact h.symm
  have prod : c * determinant f.t g.s = 1 := by
    have h := g.orientation
    rw [eq] at h
    simp only [determinant,times] at h ⊢
    grind
  have cp : 0 < c := by
    obtain ⟨v,hv,lt⟩ := strict_t pl fa hf
    have le := ga.top v hv
    rw [eq,dot_times,hg] at le
    have ne := (Int.mul_ne_zero_iff.mp (show c * determinant f.t g.s ≠ 0 by omega)).1
    apply Int.lt_of_not_ge
    intro low
    have h := Int.mul_pos (show 0 < -c by omega) (show 0 < -dot v f.t by omega)
    rw [Int.neg_mul_neg] at h
    omega
  have d : 0 < determinant f.t g.s := by
    apply Int.lt_of_mul_lt_mul_left _ (Int.le_of_lt cp)
    rw [Int.mul_zero,prod]; decide
  have lower := Int.mul_le_mul_of_nonneg_left (show 1 ≤ determinant f.t g.s by omega)
    (Int.le_of_lt cp)
  rw [Int.mul_one,prod] at lower
  rw [eq,show c = 1 by omega,times_one]

theorem opposite_parallel (fa : Facet V f) (ga : Facet V g)
    (hf : f.m = 0) (hg : g.m = 0) (lo : f.lo < 0) (hi : 0 < f.hi) :
    determinant f.t g.t = 0 := by
  obtain ⟨x,hx,l⟩ := fa.ends false
  obtain ⟨y,hy,r⟩ := fa.ends true
  have low := ga.top x hx
  have high := ga.top y hy
  rw [det_expand f.orientation x g.t,l.1,hf,Int.mul_zero,Int.zero_add,l.2,hg] at low
  rw [det_expand f.orientation y g.t,r.1,hf,Int.mul_zero,Int.zero_add,r.2,hg] at high
  change determinant f.t g.t * f.lo ≤ 0 at low
  change determinant f.t g.t * f.hi ≤ 0 at high
  have h := Int.le_of_mul_le_mul_right (Int.le_trans high (Int.le_of_eq (Int.zero_mul _).symm)) hi
  apply Int.le_antisymm h
  apply Int.le_of_not_gt
  intro small
  have := Int.mul_pos (show 0 < -determinant f.t g.t by omega) (show 0 < -f.lo by omega)
  rw [Int.neg_mul_neg] at this
  omega

theorem vertex_parallel (vert : Vertex V f g O false) (ea : Facet V e) (hm : e.m = 0) :
    determinant f.t e.t = 0 ∨ determinant g.t e.t = 0 := by
  have mx : MaxAt V O e.t := ⟨vert.mem,fun v hv => by rw [dot_origin,← hm]; exact ea.top _ hv⟩
  have signs := vert.sector.mp mx
  have ff := vert.rim.1
  have gg := vert.rim'.1
  rw [dot_origin] at ff gg
  obtain ⟨w,hw,eq,ne⟩ : ∃ w ∈ V, dot w e.t = 0 ∧ w ≠ O := by
    obtain ⟨a,ha,ra⟩ := ea.ends false
    obtain ⟨d,hd,rd⟩ := ea.ends true
    by_cases h : a = O
    · refine ⟨d,hd,rd.1.trans hm,?_⟩
      intro low
      have l : dot a e.s = e.lo := ra.2
      have r : dot d e.s = e.hi := rd.2
      rw [h] at l
      rw [low] at r
      have := e.proper
      omega
    exact ⟨a,ha,ra.1.trans hm,h⟩
  have lf := vert.first.top _ hw
  have lg := vert.second.top _ hw
  have line := vert.expand w e.t
  rw [eq,Int.mul_zero] at line
  have left := Int.mul_nonpos_of_nonneg_of_nonpos signs.1 (show dot w f.t ≤ 0 by omega)
  have right := Int.mul_nonpos_of_nonneg_of_nonpos signs.2 (show dot w g.t ≤ 0 by omega)
  by_cases z : determinant f.t e.t = 0
  · exact .inl z
  by_cases u : determinant g.t e.t = 0
  · exact .inr u
  exfalso
  apply ne
  have nz : determinant f.t g.t ≠ 0 := by
    intro eq
    have := vert.angle
    rw [eq,Int.mul_zero] at this
    omega
  apply dot_pair_injective nz
  · rw [dot_origin]
    have m : (orient (!false) * determinant g.t e.t) * dot w f.t = 0 := by omega
    exact (Int.mul_eq_zero.mp m).resolve_left (fun h => u (by simpa [orient] using h))
  · rw [dot_origin]
    have m : (orient false * determinant f.t e.t) * dot w g.t = 0 := by omega
    exact (Int.mul_eq_zero.mp m).resolve_left (fun h => z (by simpa [orient] using h))

theorem lane_of_same_t (u : OnGrid p q f) (w : OnGrid p q g) (eq : f.t = g.t)
    (hi hj : Bool) (hx : Lane f.T (faceAxis f hi) N x) : Lane g.T (faceAxis g hj) N x := by
  have h : f.T = g.T := by simp only [Face.T,u.1,u.2,w.1,w.2,eq]
  have e : faceAxis f hi = faceAxis g hi := by simp only [faceAxis,u.1,u.2,w.1,w.2,eq]
  rw [e,h] at hx
  by_cases ne : hi = hj
  · rw [← ne]; exact hx
  have hf : hj = !hi := by cases hi <;> cases hj <;> simp at ne ⊢
  rw [hf,axis_flip]
  exact ⟨by rw [projection_neg,Int.natAbs_neg]; exact hx.1,hx.2⟩

theorem FanRays.contains (fan : FanRays p q V rs) (pl : HasPlane V)
    (gr : OnGrid p q e) (sm : SmallFace e) (ea : Facet V e) (hm : e.m = 0)
    (hx : Lane e.T (faceAxis e hi) N x) : ∃ r ∈ rs, Lane r.1 r.2 N x := by
  cases fan with
  | none no => exact (no e gr sm ea hm).elim
  | edge f grid _ fa hf lo up =>
    have eq := same_t pl fa ea hf hm (opposite_parallel fa ea hf hm lo up)
    exact ⟨_,List.mem_cons_self,lane_of_same_t gr grid eq _ true hx⟩
  | corner f g grid _ _ vert =>
    rcases vertex_parallel vert ea hm with left|right
    · have eq := same_t pl vert.first ea (vert.rim.1.symm.trans (dot_origin _)) hm left
      exact ⟨_,List.mem_cons_self,lane_of_same_t gr grid eq _ true hx⟩
    · have eq := same_t pl vert.second ea (vert.rim'.1.symm.trans (dot_origin _)) hm right
      have grid' : OnGrid p q g := ⟨vert.grid.1.trans grid.1,vert.grid.2.trans grid.2⟩
      exact ⟨_,.tail _ List.mem_cons_self,lane_of_same_t gr grid' eq _ false hx⟩

#print axioms fan_exists
#print axioms FanRays.contains
end Arena.Alt.Trace

