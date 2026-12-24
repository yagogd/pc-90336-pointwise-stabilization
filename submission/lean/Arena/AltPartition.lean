import Arena.AltWalk

/-! A common winning region for all rational transverse perturbations. Unlike
arguments via winding forts, this also handles rows admitting no forced
incidences: such rows are automatically on the other side of every cut. -/
namespace Arena.Alt

variable {I E : Type}

def Game.Planar (g : Game I E) (d : I → E → Site) : Prop :=
  ∀ (P Q : I → Prop), (∀ i, P i → Q i → False) →
    ∀ {i j : I} {n m : Nat} {w v : Site},
      g.Walk d (fun i _ => P i) i i n w → g.Walk d (fun i _ => Q i) j j m v →
      determinant w v = 0

def score (d : I → E → Site) (q : Site) (i : I) (e : E) := projection q (d i e)

structure Game.Split (g : Game I E) (d : I → E → Site) (q : Site) where
  low : I → Prop
  p : I → Int
  v : I → Int
  permit : g.slow low (score d q) p
  reply : g.fast (fun i => ¬low i) (score d q) g.scale v

def Game.NoTotal (g : Game I E) (d : I → E → Site) : Prop :=
  ∀ q : Site, 0 < q.1 → ¬∃ p, g.slow (fun _ => True) (score d q) p

def Game.NoPartial (g : Game I E) (d : I → E → Site) : Prop :=
  ∀ q : Site, 0 < q.1 → ∀ A p, g.slow A (score d q) p → ∀ i, ¬A i

theorem Game.NoPartial.total {g : Game I E} {d : I → E → Site}
    (h : g.NoPartial d) (start : ∃ _i : I, True) : g.NoTotal d := by
  rintro q hq ⟨p,hp⟩
  obtain ⟨i,_⟩ := start
  exact h q hq _ _ hp i trivial

theorem Game.split_exists (g : Game I E) (d : I → E → Site) (q : Site) :
    Nonempty (g.Split d q) := by
  obtain ⟨A,p,v,perm,rep⟩ := g.scalar (score d q)
  exact ⟨⟨A,p,v,perm,rep⟩⟩

variable {g : Game I E} {d : I → E → Site} {q r s : Site}

theorem Game.Split.some_high (a : g.Split d q) (absent : g.NoTotal d)
    (hq : 0 < q.1) : ∃ i, ¬ a.low i := by
  apply Classical.byContradiction
  intro no
  have all (i : I) : a.low i := Classical.byContradiction (fun h => no ⟨i,h⟩)
  apply absent q hq
  refine ⟨a.p,fun i _ => ?_⟩
  exact g.mono _ _ _ (a.permit i (all i)) (fun e he => ⟨trivial,he.2⟩)

theorem Game.Split.high_loop (a : g.Split d q) (absent : g.NoTotal d)
    (hq : 0 < q.1) :
    ∃ i n w, g.Walk d (fun i _ => ¬a.low i) i i n w ∧ 0 < projection q w := by
  let R (i : I) (e : E) := ¬a.low i ∧
    a.v i < (g.scale : Int) * score d q i e + a.v (g.next i e)
  have succ (i : I) (hi : ¬ a.low i) : ∃ e, ¬a.low (g.next i e) ∧ R i e := by
    obtain ⟨e,_,h,hg⟩ := a.reply i hi _ (g.total i)
    exact ⟨e,h,hi,hg⟩
  obtain ⟨i,n,w,hn,_,path⟩ := g.loop d R _ (a.some_high absent hq) succ
  refine ⟨i,n,w,path.imp (fun _ _ h => h.1), ?_⟩
  exact path.pos a.v q (K:=g.scale) (by simp [scale]) hn (fun i e he => he.2)

theorem Game.Split.mixed_loop (a : g.Split d q) (b : g.Split d r)
    {i : I} (ha : a.low i) (hb : ¬b.low i) :
    ∃ j n w, g.Walk d (fun i _ => a.low i) j j n w ∧
      projection q w ≤ 0 ∧ 0 < projection r w := by
  let P (i : I) := a.low i ∧ ¬b.low i
  let R (i : I) (e : E) := a.low i ∧
    score d q i e + a.p (g.next i e) ≤ a.p i ∧
    b.v i < (g.scale : Int)*score d r i e + b.v (g.next i e)
  have succ (i : I) (h : P i) : ∃ e, P (g.next i e) ∧ R i e := by
    obtain ⟨e,⟨hj,hp⟩,h',hv⟩ := b.reply i h.2 _ (a.permit i h.1)
    exact ⟨e,⟨hj,h'⟩,h.1,hp,hv⟩
  obtain ⟨j,n,w,hn,_,path⟩ := g.loop d R P ⟨i,ha,hb⟩ succ
  refine ⟨j,n,w,path.imp (fun _ _ h => h.1),
    path.nonpos a.p q (fun _ _ h => h.2.1),?_⟩
  exact path.pos b.v r (K:=g.scale) (by simp [scale]) hn (fun _ _ h => h.2.2)

private theorem transverse_ne {w : Site} (hq : 0 < q.1) (hr : 0 < r.1)
    (low : projection q w ≤ 0) (high : 0 < projection r w) : w.2 ≠ 0 := by
  intro zero
  simp only [projection, zero, Int.mul_zero, Int.add_zero] at low high
  have wp : 0 < w.1 := Int.lt_of_mul_lt_mul_left (by rw [Int.mul_zero]; exact high)
    (Int.le_of_lt hr)
  have := Int.mul_pos hq wp
  omega

private theorem det_trans {w u z q : Site} (hz : 0 < projection q z)
    (ha : determinant w z = 0) (hb : determinant u z = 0) : determinant w u = 0 := by
  have prod : determinant w u * projection q z = 0 := by
    have eq : determinant w u * projection q z =
        determinant w z * projection q u - determinant u z * projection q w := by
      unfold determinant projection
      grind
    rw [eq,ha,hb]
    simp
  exact (Int.mul_eq_zero.mp prod).resolve_right (by omega)

private theorem perp_of_transverse {w : Site} (h : w.2 ≠ 0) :
    ∃ s : Site, 0 < s.1 ∧ ∀ u, determinant w u = 0 → projection s u = 0 := by
  by_cases pos : 0 < w.2
  · refine ⟨(w.2,-w.1),pos,?_⟩
    intro u h
    simp only [determinant,projection,Int.neg_mul] at h ⊢
    omega
  refine ⟨(-w.2,w.1),show 0 < -w.2 by omega,?_⟩
  intro u h
  simp only [determinant,projection,Int.neg_mul] at h ⊢
  omega

/-- All complementary regions are the same. A node separating two games
would supply a transverse closed walk. For the tilt perpendicular to that
walk, positive cycles would both have to meet and avoid this region. -/
theorem Game.Split.low_mono (a : g.Split d q) (b : g.Split d r)
    (pl : g.Planar d) (absent : g.NoTotal d) (hq : 0 < q.1) (hr : 0 < r.1)
    (i : I) (ha : a.low i) : b.low i := by
  apply Classical.byContradiction
  intro hb
  obtain ⟨j,n,w,walk,lower,higher⟩ := a.mixed_loop b ha hb
  obtain ⟨s,hs,ortho⟩ := perp_of_transverse (transverse_ne hq hr lower higher)
  obtain ⟨k,m,z,other,pos⟩ := a.high_loop absent hq
  have par {l t u} (p : g.Walk d (fun i _ => a.low i) l l t u) : projection s u = 0 := by
    apply ortho
    exact det_trans pos
      (pl _ _ (fun _ h nh => nh h) walk other)
      (pl _ _ (fun _ h nh => nh h) p other)
  obtain ⟨c⟩ := g.split_exists d s
  have incl (x : I) (hx : a.low x) : c.low x := by
    apply Classical.byContradiction
    intro nh
    obtain ⟨l,t,u,p,_,positive⟩ := a.mixed_loop c hx nh
    have := par p
    omega
  obtain ⟨l,t,u,p,positive⟩ := c.high_loop absent hs
  have := ortho _ (pl _ _ (fun x h nh => nh (incl x h)) walk p)
  omega

def Game.Response (g : Game I E) (A : I → Prop) (R : I → E → Prop) : Prop :=
  ∀ i, A i → ∀ s, g.good i s → ∃ e, s e ∧ A (g.next i e) ∧ R i e

def Game.Positive (g : Game I E) (d : I → E → Site) (q : Site) (R : I → E → Prop) : Prop :=
  ∀ {i n w}, 0 < n → g.Walk d R i i n w → 0 < projection q w

/-- A nonempty common region with at least one internal strictly positive
response relation for each rational slope. -/
theorem Game.common_region (pl : g.Planar d) (absent : g.NoTotal d) :
    ∃ A : I → Prop, (∃ i, A i) ∧ (g.NoPartial d → ∀ i, A i) ∧
      ∀ q : Site, 0 < q.1 → ∃ R, g.Response A R ∧ g.Positive d q R := by
  obtain ⟨a⟩ := g.split_exists d (1,0)
  refine ⟨fun i => ¬a.low i, a.some_high absent (by decide), ?_, ?_⟩
  · intro no
    exact no _ (by decide) _ _ a.permit
  intro q hq
  obtain ⟨b⟩ := g.split_exists d q
  let R (i : I) (e : E) := b.v i < (g.scale : Int) * score d q i e + b.v (g.next i e)
  refine ⟨R,?_,?_⟩
  · intro i hi s hs
    have h : ¬b.low i := fun e => hi (b.low_mono a pl absent hq (by decide) _ e)
    obtain ⟨e,he,hj,r⟩ := b.reply i h s hs
    exact ⟨e,he,fun z => hj (a.low_mono b pl absent (by decide) hq _ z),r⟩
  · intro i n w hn h
    exact h.pos b.v q (K:=g.scale) (by simp [scale]) hn (fun _ _ t => t)

end Arena.Alt
