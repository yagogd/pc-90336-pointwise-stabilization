import Arena.TiltSpan
import Arena.TiltRay

/-! A class of attainable integral increments generated from zero.
Anchors are given by support inequalities. This is a mathematical
inductive predicate only, never an executable membership test. -/
namespace Arena.Slope

inductive Linked (b : Field) (p q : Nat) : Site → Prop
  | start : Linked b p q O
  | push {v a : Site} {k : Int} {l : Template} (loc : Accessible b p q v)
      (pl : TPeriodic p q l) (vl : Valid b l) (mv : IntegerCell p q l v)
      (hk : 0 < k) (ma : Member p q l a k)
      (P : Site → Site) (prev : ∀ t, Linked b p q (P t))
      (bound : ∀ t, dot a t ≤ k * dot (P t) t) : Linked b p q v

def Anchor (b : Field) (p q : Nat) (a : Site) (k : Int) : Prop :=
  ∀ t, ∃ u, Linked b p q u ∧ dot a t ≤ k * dot u t

def Crossing (b : Field) (p q : Nat) (t : Site) : Prop :=
  ∃ l v w, TPeriodic p q l ∧ Valid b l ∧ IntegerCell p q l v ∧ IntegerCell p q l w ∧
    dot v t ≤ 0 ∧ 0 < dot w t

def Under (d : Signed) (p q : Nat) (v : Site) (k : Int) : Prop :=
  ∀ i, dot v i ≤ k*d (lattice p q i)

structure Setting (b : Field) (p q D : Nat) (d : Signed) : Prop where
  hp : 0 < p
  hq : 0 < q
  per : Axial b p q
  stable : Stable b
  grad : GradientBound b D
  cap : Cap b d

variable {b : Field} {p q D r : Nat} {s t x y v w a : Site}
  {F H d : Signed} {l : Template} {k c : Int}

theorem setting_of_explosive (hp : 0 < p) (hq : 0 < q) (per : Axial b p q) (hb : Stable b)
    (he : Explosive b) : ∃ D d, Setting b p q D d := by
  obtain ⟨D,g⟩ := (explosive_iff_gradient hp hq per hb).mp he
  obtain ⟨d,h⟩ := cap_exists hb g
  exact ⟨D,d,hp,hq,per,hb,g,h⟩

theorem Linked.accessible (h : Linked b p q v) (hb : Stable b) : Accessible b p q v := by
  cases h with
  | start => exact accessible_zero hb p q
  | push a => exact a

theorem Linked.anchor (h : Linked b p q v) : Anchor b p q v 1 :=
  fun _ => ⟨v,h,by rw [Int.one_mul]; exact Int.le_refl _⟩

theorem Anchor.push (h : Anchor b p q a k) (hk : 0 < k)
    (pl : TPeriodic p q l) (vl : Valid b l) (ma : Member p q l a k)
    (mv : IntegerCell p q l v) (loc : Accessible b p q v) : Linked b p q v :=
  Linked.push loc pl vl mv hk ma (fun t => Classical.choose (h t))
    (fun t => (Classical.choose_spec (h t)).1) (fun t => (Classical.choose_spec (h t)).2)

theorem Anchor.mix (ha : Anchor b p q a k) (hv : Anchor b p q v c)
    (hk : 0 < k) (hc : 0 < c) : Anchor b p q (shift a v) (k+c) := by
  intro t
  obtain ⟨u,lu,h⟩ := ha t
  obtain ⟨w,lw,g⟩ := hv t
  rw [dot_symm (shift _ _),dot_shift,dot_symm t a,dot_symm t v]
  by_cases e : dot u t ≤ dot w t
  · have := Int.mul_le_mul_of_nonneg_left e (Int.le_of_lt hk)
    exact ⟨w,lw,by rw [Int.add_mul]; omega⟩
  · have := Int.mul_le_mul_of_nonneg_left (show dot w t ≤ dot u t by omega) (Int.le_of_lt hc)
    exact ⟨u,lu,by rw [Int.add_mul]; omega⟩

theorem Anchor.scale (ha : Anchor b p q a k) (hc : 0 ≤ c) :
    Anchor b p q (times c a) (c*k) := by
  intro t
  obtain ⟨u,lu,h⟩ := ha t
  exact ⟨u,lu,by rw [dot_left,Int.mul_assoc]; exact Int.mul_le_mul_of_nonneg_left h hc⟩

theorem Linked.cross (h : Linked b p q v) (hp : 0 < p) (hq : 0 < q)
    (pos : 0 < dot v t) : Crossing b p q t := by
  induction h with
  | start => rw [dot_symm,dot_zero] at pos; omega
  | @push z a k l _ pl vl mz hk ma P _ bound ih =>
    by_cases h : 0 < dot a t
    · apply ih t
      apply Int.lt_of_not_ge; intro he
      have := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hk) he
      have := bound t
      omega
    · obtain ⟨u,mu,le⟩ := ma.integer_ge hp hq pl hk (times (-1) t)
      rw [dot_times,dot_times,Int.neg_mul,Int.one_mul,Int.neg_mul,Int.one_mul,Int.mul_neg] at le
      refine ⟨l,u,z,pl,vl,mu,mz,?_,pos⟩
      apply Int.le_of_not_gt; intro bad
      have := Int.mul_pos hk bad; omega

theorem Accessible.under (a : Accessible b p q v) (hd : Cap b d) : Under d p q v 1 := by
  obtain ⟨g,ag,hg⟩ := a
  intro i
  have := hd.dom hg (lattice p q i)
  rw [ag.at_lattice] at this
  omega

theorem Linked.under (h : Linked b p q v) (u : Setting b p q D d) : Under d p q v 1 :=
  (h.accessible u.stable).under u.cap

theorem Anchor.under (h : Anchor b p q v k) (u : Setting b p q D d) (hk : 0 < k) :
    Under d p q v k := by
  intro i
  obtain ⟨w,lw,le⟩ := h i
  have hw := lw.under u i
  rw [Int.one_mul] at hw
  exact Int.le_trans le (Int.mul_le_mul_of_nonneg_left hw (Int.le_of_lt hk))

theorem Under.scale (h : Under d p q v k) (hc : 0 ≤ c) :
    Under d p q (times c v) (c*k) := by
  intro i; rw [dot_left,Int.mul_assoc]; exact Int.mul_le_mul_of_nonneg_left (h i) hc

theorem Under.add (ha : Under d p q a k) (hv : Under d p q v c) :
    Under d p q (shift a v) (k+c) := by
  intro i
  rw [dot_symm (shift _ _),dot_shift,dot_symm i a,dot_symm i v,Int.add_mul]
  exact Int.add_le_add (ha i) (hv i)

theorem Under.weaken (h : Under d p q v k) (u : Setting b p q D d) (e : k ≤ c) :
    Under d p q v c := fun i =>
  Int.le_trans (h i) (Int.mul_le_mul_of_nonneg_right e (u.cap.nonnegative u.stable _))

theorem Under.cancel (h : Under d p q (times c v) (c*k)) (hc : 0 < c) :
    Under d p q v k := by
  intro i
  have := h i
  rw [dot_left,Int.mul_assoc] at this
  exact Int.le_of_mul_le_mul_left this hc

end Arena.Slope
