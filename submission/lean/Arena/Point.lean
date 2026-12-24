import Arena.PointFront

/-!
The Boolean point test is equivalent to a uniform oscillation bound over
all stabilizers. This isolates only the point case of the Levine problem.
The proof of necessity first normalizes by compact perturbations and then
turns any residual half-plane fort into a full front, which is incompatible
with uniform oscillation.
-/
namespace Arena.Point

variable {b c v : Field} {p q M D : Nat}

theorem transport_forward (eq : Represents b c v) (small : ∀ x, v x ≤ M)
    (bound : OscillationBound b D) : OscillationBound c (D+M) := by
  intro u hu x y
  have hv : Stabilizer b (fun t => v t + u t) := by
    intro t
    have e := eq t
    have a := hu t
    simp only [incoming] at e a ⊢
    omega
  have cmp := bound _ hv x y
  have := small y
  change v x + u x ≤ v y + u y + D at cmp
  omega

theorem recurrent_activates (hb : Stable b) (per : Axial b p q)
    (hp : 0 < p) (hq : 0 < q) (rec' : Recurrent b) (bound : OscillationBound b D) :
    ∃ seeds, Activates b seeds := by
  rw [← passesForts_iff_activates per hp hq,passesForts_iff_normals per hp hq]
  intro n hn half
  obtain ⟨m,hm,fr⟩ := recurrent_front hb rec' per hp hq hn half
  exact fr.unbounded hb per hp hq hm D bound

theorem representative_of_oscillation (hb : Stable b) (per : Axial b p q)
    (hp : 0 < p) (hq : 0 < q) (bound : OscillationBound b D) :
    FortRepresentative b p q := by
  obtain ⟨c,v,pv,small,eq,stable,rec'⟩ :=
    recurrent_normalization hb per (controlled_of_oscillation bound)
  have hc := residual_axial per pv
  rw [eq.residual] at hc
  exact ⟨c,v,pv,eq,stable,recurrent_activates stable hc hp hq rec'
    (transport_forward eq small bound)⟩

theorem representative_iff (hb : Stable b) (per : Axial b p q) (hp : 0 < p) (hq : 0 < q) :
    FortRepresentative b p q ↔ ∃ D, OscillationBound b D := by
  constructor
  · intro h
    exact ⟨_,h.bound per hp hq⟩
  · rintro ⟨D,h⟩
    exact representative_of_oscillation hb per hp hq h

/-- The effective point test is necessary as well as sufficient for a
uniform bound on all differences, regardless of the period sizes. -/
theorem pointTest_iff (a : Input) :
    pointTest a = true ↔ ∃ D, OscillationBound (background a) D := by
  rw [pointTest_spec,representative_iff (background_stable a) (background_axial a)
    (Nat.succ_pos _) (Nat.succ_pos _)]

theorem pointTest_iff_bounded (a : Input) :
    pointTest a = true ↔ ∃ D : Nat, ∀ v, Stabilizer (background a) v →
      (∃ M, ∀ x, v x ≤ M) → ∀ x y, v x ≤ v y + D := by
  simp only [pointTest_iff,oscillation_iff_bounded (background_stable a)]

def pointBound (a : Input) : Nat :=
  fortBound (width a) (height a) + toll (width a + height a) 0

theorem pointTest_explicit (a : Input) :
    pointTest a = true ↔ OscillationBound (background a) (pointBound a) := by
  exact ⟨fun h => (pointTest_sound h).1,fun h => (pointTest_iff a).mpr ⟨_,h⟩⟩

theorem pointTest_exact_bound (a : Input) (D : Nat) (bound : OscillationBound (background a) D) :
    OscillationBound (background a) (pointBound a) :=
  (pointTest_explicit a).mp ((pointTest_iff a).mpr ⟨D,bound⟩)

/-- The original choice of periods, including redundant ones, cannot affect
the outcome, which depends only on the background on the infinite plane. -/
theorem pointTest_invariant {a a' : Input} (h : background a = background a') :
    pointTest a = pointTest a' := by
  have iff' : pointTest a = true ↔ pointTest a' = true := by rw [pointTest_iff,pointTest_iff,h]
  cases ha : pointTest a <;> cases ha' : pointTest a' <;> simp [ha,ha'] at iff' ⊢

/-- A compact perturbation of a periodic potential in the recurrent
representative cannot lift any site above the top of that potential. -/
theorem compact_maximum (eq : Represents b c v) (small : ∀ x, v x ≤ M)
    (rec' : Recurrent c) {h : Field} (hc : Compact h) (hr : Raises b h) (x : Site) :
    h x + v x ≤ M := by
  obtain ⟨r,cut⟩ := hc
  obtain ⟨B,hB⟩ := bound_list h (fortSquare r)
  have maxh (y : Site) : h y ≤ B := by
    by_cases small : radius y ≤ r
    · exact hB y (radius_mem small)
    · rw [cut y (by omega)]
      exact Nat.zero_le _
  let u : Field := fun y => B+M-(h y + v y)
  have top (y : Site) : u y + (h y + v y) = B+M :=
    Nat.sub_add_cancel (Nat.add_le_add (maxh y) (small y))
  have ok : Stabilizer c u := by
    intro y
    have e := eq y
    have a := hr y
    have := top y
    have := top (E y)
    have := top (W y)
    have := top (N y)
    have := top (S y)
    simp only [incoming] at e a ⊢
    omega
  obtain ⟨z,_,least⟩ := min_at (fun _ : Site => True) u O trivial
  have low (t : Site) := least t trivial
  obtain ⟨y,hy,far⟩ := rec' _ (min_fort ok low) r
  have e : u y = u z := of_decide_eq_true hy
  have := top x
  have := top y
  have := low x
  have := cut y far
  have := small y
  omega

def RecurrentRepresentative (b : Field) (p q : Nat) : Prop :=
  ∃ c v : Field, Axial v p q ∧ Represents b c v ∧ Stable c ∧ Recurrent c

theorem bounded_compact (hp : 0 < p) (hq : 0 < q)
    (h : RecurrentRepresentative b p q) : Controlled b (toll (p+q) 0) := by
  obtain ⟨c,v,pv,eq,stable,rec'⟩ := h
  obtain ⟨w,_,ew,small⟩ := eq.normalized stable pv hp hq
  intro u hc hu x
  have := compact_maximum ew small rec' hc hu x
  omega

theorem controlled_iff (hb : Stable b) (per : Axial b p q)
    (hp : 0 < p) (hq : 0 < q) :
    (∃ D, Controlled b D) ↔ RecurrentRepresentative b p q := by
  constructor
  · rintro ⟨D,ctl⟩
    obtain ⟨c,v,pv,_,eq,stable,rec'⟩ := recurrent_normalization hb per ctl
    exact ⟨c,v,pv,eq,stable,rec'⟩
  · intro h
    exact ⟨_,bounded_compact hp hq h⟩

theorem controlled_explicit (hb : Stable b) (per : Axial b p q)
    (hp : 0 < p) (hq : 0 < q) :
    (∃ D, Controlled b D) ↔ Controlled b (toll (p+q) 0) :=
  ⟨fun h => bounded_compact hp hq ((controlled_iff hb per hp hq).mp h),fun h => ⟨_,h⟩⟩

/-- Structural split of a negative point test. Neither branch here decides
whether a positive mass still causes explosion. -/
theorem not_point (a : Input) (no : pointTest a = false) :
    (∃ h, Compact h ∧ Raises (background a) h ∧
        ∃ x, toll (width a + height a) 0 < h x) ∨
    ∃ c v n, Axial v (width a) (height a) ∧ Represents (background a) c v ∧ Stable c ∧
      Recurrent c ∧ n ≠ O ∧ FullFront c n := by
  have hb := background_stable a
  have per := background_axial a
  have hp : 0 < width a := Nat.succ_pos _
  have hq : 0 < height a := Nat.succ_pos _
  by_cases ctl : Controlled (background a) (toll (width a + height a) 0)
  · obtain ⟨c,v,pv,_,eq,st,rec'⟩ := recurrent_normalization hb per ctl
    have pc := residual_axial per pv
    rw [eq.residual] at pc
    have fail : ¬ ∀ n : Site, n ≠ O → ¬ HalfFort c n := by
      intro h
      have passes := (passesForts_iff_normals pc hp hq).mpr h
      have yes := (pointTest_spec a).mpr ⟨_,_,pv,eq,st,(passesForts_iff_activates pc hp hq).mp passes⟩
      rw [no] at yes
      contradiction
    right
    apply Classical.byContradiction
    intro none
    apply fail
    intro n ne hf
    obtain ⟨m,hm,fr⟩ := recurrent_front st rec' pc hp hq ne hf
    exact none ⟨c,v,m,pv,eq,st,rec',hm,fr⟩
  · left
    apply Classical.byContradiction
    intro none
    apply ctl
    intro h hc hr x
    exact Nat.le_of_not_gt (fun e => none ⟨h,hc,hr,x,e⟩)

end Arena.Point
