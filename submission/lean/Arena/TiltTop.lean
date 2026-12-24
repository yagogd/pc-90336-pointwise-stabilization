import Arena.TiltLocked

/-! Existence of an exact rational maximal band rate. Only the finite
set of tight-edge codes needs to be bounded, and the bound is used
for this existence argument only. -/
namespace Arena.Slope

theorem finite_ratio_top {α : Type} (P : α → Int → Int → Prop) (xs : List α)
    (pos : ∀ i a c, P i a c → 0 < c)
    (agree : ∀ i a c n k, P i a c → P i n k → n*c ≤ a*k)
    (ex : ∃ i ∈ xs, ∃ a c, P i a c) :
    ∃ i ∈ xs, ∃ a c, P i a c ∧ ∀ j ∈ xs, ∀ n k, P j n k → n*c ≤ a*k := by
  classical
  let Q := fun i => ∃ a c, P i a c
  have pick (i : α) : ∃ z : Int × Int, Q i → P i z.1 z.2 := by
    by_cases h : Q i
    · obtain ⟨a,c,ha⟩ := h; exact ⟨(a,c),fun _ => ha⟩
    · exact ⟨(0,1),fun u => False.elim (h u)⟩
  let a := fun i => (Classical.choose (pick i)).1
  let c := fun i => (Classical.choose (pick i)).2
  have valid (i : α) (h : Q i) : P i (a i) (c i) := Classical.choose_spec (pick i) h
  have plus (i : α) (h : Q i) : 0 < c i := pos _ _ _ (valid i h)
  obtain ⟨i,mi,hi,spec⟩ := fraction_min Q (fun i => -a i) c xs (fun i _ => plus i) ex
  refine ⟨i,mi,a i,c i,valid i hi,?_⟩
  intro j mj n k h
  have hj : Q j := ⟨n,k,h⟩
  have mx := spec j mj hj
  rw [Int.neg_mul,Int.neg_mul] at mx
  exact fraction_trans (pos _ _ _ h) (plus j hj) (plus i hi) (agree _ _ _ _ _ (valid j hj) h)
    (by omega)

variable {b : Field} {p q D : Nat} {s t : Site}

def HasKey (b : Field) (p q : Nat) (t : Site) (D : Nat) (i : List Int) (n k : Int) : Prop :=
  ∃ l F, Mark b p q t n k l F ∧ key p q D l k F = i

theorem marks_top (hp : 0 < p) (hq : 0 < q) (grad : GradientBound b D)
    (ex : ∃ n k l F, Mark b p q t n k l F) :
    ∃ n k l F, Mark b p q t n k l F ∧ ∀ a c l' H, Mark b p q t a c l' H → a*k ≤ n*c := by
  have pos : ∀ i n k, HasKey b p q t D i n k → 0 < k := by
    rintro i n k ⟨_,_,mk,_⟩; exact mk.pos
  have same : ∀ i a c n k, HasKey b p q t D i a c → HasKey b p q t D i n k → n*c ≤ a*k := by
    rintro i a c n k ⟨_,_,m,e⟩ ⟨_,_,m',e'⟩
    exact m.compare m' hp hq grad (e.trans e'.symm)
  obtain ⟨n,k,l,F,m⟩ := ex
  have hm := m.fit.key_mem m.pos m.valid (m.band.local.slope grad) p q
  obtain ⟨i,_,a,c,⟨l',H,v,_⟩,high⟩ := finite_ratio_top (HasKey b p q t D) (allKeys p q D)
    pos same ⟨_,hm,n,k,l,F,m,rfl⟩
  refine ⟨a,c,l',H,v,?_⟩
  intro j d ll w u
  exact high _ (u.fit.key_mem u.pos u.valid (u.band.local.slope grad) p q)
    j d ⟨ll,w,u,rfl⟩

theorem Frame.end_exists (fr : Frame p q t s) (hb : Stable b) (grad : GradientBound b D) :
    ∃ n k, EndRate b p q t n k := by
  by_cases zero : Pass b p q t 0 1
  · obtain ⟨a,c,l,F,mc,_⟩ := zero.mark fr hb (by decide) (by decide) (attain_zero hb p q t 1)
    obtain ⟨n,k,l',G,m,high⟩ := marks_top (t:=t) fr.hp fr.hq grad ⟨a,c,l,F,mc⟩
    have atn := m.attain fr.hp fr.hq
    refine ⟨n,k,m.nonneg,m.pos,atn,fun go => ?_⟩
    obtain ⟨a',c',ll,w,v,gt⟩ := go.mark fr hb m.pos m.nonneg atn
    exact Int.not_le_of_gt gt (high _ _ _ _ v)
  · exact ⟨0,1,by decide,by decide,attain_zero hb p q t 1,zero⟩

theorem Frame.top_exists (fr : Frame p q t s) (hb : Stable b) (per : Axial b p q)
    (grad : GradientBound b D) : ∃ n k, TopRate b p q t n k := by
  obtain ⟨n,k,e⟩ := fr.end_exists hb grad
  exact ⟨n,k,e.top fr per grad⟩

/-- At the true upper endpoint there is a uniform, additive bound for
each prescribed gradient test. This statement quantifies over every
starting site, not only over a chosen representative. -/
theorem Frame.sharp (fr : Frame p q t s) (hb : Stable b) (per : Axial b p q)
    (grad : GradientBound b D) :
    ∃ n k, TopRate b p q t n k ∧ ¬Pass b p q t n k ∧
      ∀ D₀, RiseBound b p q t s D₀ n k := by
  obtain ⟨n,k,e⟩ := fr.end_exists hb grad
  exact ⟨n,k,e.top fr per grad,e.2.2.2,e.bound fr per⟩

end Arena.Slope
