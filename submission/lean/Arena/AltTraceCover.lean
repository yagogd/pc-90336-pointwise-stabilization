import Arena.AltTraceFan

/-! All points of small support in a two-dimensional fan eventually
lie either deep in a vertex sector or in a fixed zero-cost lane. The
lane width is the chosen depth and does not depend on the bound for
the support. -/
namespace Arena.Alt.Trace
open Arena.Point Arena.Slope Arena.Pinned
open Arena.Finite (support)

variable {V : List Site} {p q N : Nat} {f g : Face} {rs : Rays}
    {v x X Y d Z : Site} {hi : Bool}

theorem forward_eval (det : determinant X Y ≠ 0) (orth : projection Y d = 0)
    (pos : 0 < projection X d) (slope : 0 < projection Z d) (A : Nat) (K : Int) :
    ∃ T : Int, ∀ x, (projection Y x).natAbs ≤ A → T ≤ projection X x → K ≤ projection Z x := by
  let R := (radius X + radius Y) * (A+(projection X d).natAbs)
  let k := K.natAbs + radius Z * R
  refine ⟨(k:Int) * (projection X d).natAbs,?_⟩
  intro x hx large
  obtain ⟨y,j,hy,hj,rfl⟩ := decompose (k:=k) det orth pos hx large
  change radius y ≤ R at hy
  have bound : (projection Z y).natAbs ≤ radius Z * R :=
    Nat.le_trans (dot_radius Z y) (Nat.mul_le_mul_left _ hy)
  have lower := Int.mul_le_mul_of_nonneg_left (show 1 ≤ projection Z d by omega)
    (show (0:Int) ≤ j by omega)
  rw [Int.mul_one] at lower
  rw [projection_shift,show projection Z (times j d) = _ from projection_sc Z _ _]
  unfold k at hj
  omega

theorem large_eval (det : determinant X Y ≠ 0) (orth : projection Y d = 0)
    (pos : 0 < projection X d) (slope : 0 < projection Z d) (A : Nat) (K : Int) :
    Exterior (fun x => (projection Y x).natAbs ≤ A → 0 ≤ projection X x → K ≤ projection Z x) := by
  obtain ⟨T,ev⟩ := forward_eval det orth pos slope A K
  exact (wide det A T).imp (by
    intro x big low high
    exact ev x low (by have := big low; omega))

def Covered (p q : Nat) (V : List Site) (rs : Rays) (N : Nat) (K : Int) (x : Site) :=
  support (lifted p q V) x ≤ K → NearVertex p q V N x ∨ ∃ r ∈ rs, Lane r.1 r.2 N x

theorem FanRays.flank (fan : FanRays p q V rs) (pl : HasPlane V)
    (gr : OnGrid p q f) (sm : SmallFace f) (vtx : Vertex V f g v hi) (N : Nat) (K : Int) :
    Exterior (fun x => (projection (faceAxis f hi) x).natAbs ≤ N →
      0 ≤ projection (faceAxis g (!hi)) x → Covered p q V rs N K x) := by
  have orth : projection (faceAxis f hi) f.T = 0 := faceAxis_null _ _
  have pos : 0 < projection (faceAxis g (!hi)) f.T := vtx.tangent
  by_cases zero : f.m = 0
  · have gain : 0 < projection f.T f.T := self_pos (tangent_ne f)
    exact (large_eval vtx.det orth pos gain N 0).imp (by
      intro x big low high _
      exact .inr (fan.contains pl gr sm vtx.first zero ⟨low,big low high⟩))
  have gain : 0 < projection (liftSlope p q v) f.T := by
    change 0 < dot (liftSlope p q v) (lattice f.p f.q f.t)
    rw [gr.1,gr.2,lift_lattice,vtx.rim.1]
    have := f.nonneg
    exact Int.mul_pos (by rw [← gr.1,← gr.2]; exact f.area_pos) (by omega)
  exact (large_eval vtx.det orth pos gain N (K+1)).imp (by
    intro x big low high small
    have := lift_ge (p:=p) (q:=q) vtx.mem x
    have le : K+1 ≤ dot (liftSlope p q v) x := big low high
    omega)

theorem FanRays.sector (fan : FanRays p q V rs) (pl : HasPlane V)
    (gr : OnGrid p q f) (sm : SmallFace f) (sg : SmallFace g)
    (vtx : Vertex V f g v hi) (N : Nat) (K : Int) :
    Exterior (fun x => MaxAt V v (liftSlope p q x) → Covered p q V rs N K x) := by
  have gg : OnGrid p q g := ⟨vtx.grid.1.trans gr.1,vtx.grid.2.trans gr.2⟩
  have low := fan.flank pl gr sm vtx N K
  have high := fan.flank pl gg sg vtx.swap N K
  simp only [Bool.not_not] at high
  apply (low.both high).imp
  rintro x ⟨l,h⟩ mx
  have eq := vtx.cone x
  rw [gr.1,gr.2] at eq
  have co := eq.mpr mx
  unfold Cone at co
  by_cases ly : (projection (faceAxis f hi) x).natAbs ≤ N
  · exact l ly co.1
  by_cases lx : (projection (faceAxis g (!hi)) x).natAbs ≤ N
  · exact h lx co.2
  exact fun _ => .inl ⟨f,g,v,hi,gr,sm,sg,vtx,by unfold Cone; omega⟩

theorem FanRays.cover (fan : FanRays p q V rs) (hp : 0 < p) (hq : 0 < q)
    (pl : HasPlane V) (N : Nat) (K : Int) :
    Exterior (fun x => support (lifted p q V) x ≤ K →
      NearVertex p q V N x ∨ ∃ r ∈ rs, Lane r.1 r.2 N x) := by
  obtain ⟨R,bd⟩ := bound_list radius V
  let fs := faceList hp hq V R
  let P (f : Face) (n : Nat) := f ∈ fs → ∀ v x, n < radius x →
    Point.Rim f false v → MaxAt V v (liftSlope p q x) → Covered p q V rs N K x
  have single (f : Face) : ∃ T, ∀ n ≥ T, P f n := by
    by_cases mf : f ∈ fs
    · obtain ⟨gr,short,fa⟩ := (faceList_spec hp hq).mp mf
      obtain ⟨v,hv,r⟩ := fa.ends false
      obtain ⟨g,fg,grid,sm,rg,a⟩ := fa.neighbor pl hv r
      have vert : Vertex V f g v false := ⟨grid,fa,fg,hv,r,rg,a⟩
      obtain ⟨T,ok⟩ := fan.sector pl gr short.2 sm vert N K
      refine ⟨T,?_⟩
      intro n hn _ w x hx rw' mx
      have e := r.unique rw'
      subst w
      exact ok x (by omega) mx
    exact ⟨0,fun _ _ h => False.elim (mf h)⟩
  obtain ⟨T,ht⟩ := Slope.finite_sync P single fs
  refine ⟨T,?_⟩
  intro x hx
  obtain ⟨f,v,fa,grid,sm,r,mx⟩ := pl.exposed hp hq (liftSlope p q x)
  have mf : f ∈ fs := (faceList_spec hp hq).mpr ⟨grid,⟨fa.t_bound bd,sm⟩,fa⟩
  exact ht _ (Nat.le_refl T) f mf mf v x hx r mx


theorem FanRays.low {H : Signed} {B : Nat} (fan : FanRays p q V rs)
    (hp : 0 < p) (hq : 0 < q) (pl : HasPlane V) (near : NearHull p q V H B)
    (N : Nat) (M : Int) :
    Exterior (fun x => H x ≤ M → NearVertex p q V N x ∨ ∃ r ∈ rs, Lane r.1 r.2 N x) := by
  refine (fan.cover hp hq pl N ((p:Int)*q*M+B)).imp ?_
  intro x ok hx
  have := near x
  have := Int.mul_le_mul_of_nonneg_left hx
    (show (0:Int) ≤ p*q from Int.mul_nonneg (by omega) (by omega))
  exact ok (by omega)

#print axioms FanRays.low

#print axioms FanRays.cover
end Arena.Alt.Trace

