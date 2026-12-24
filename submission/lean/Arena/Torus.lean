import Arena.Dynamics
import Arena.Input
import Arena.Lists

/-!
The periodic prefix for arbitrary nonnegative natural heights.
An addition is a separate field and is never periodized. Only the residual
background, after a successful finite test, enters the stable input decoder.
-/

namespace Arena.Torus

def plus (u v : Field) : Field := fun x => u x + v x

/-- Heights in the plane just after round t. -/
def state (b : Field) (t : Nat) : Field :=
  fun x => b x + incoming (count b t) x - 4 * count b t x

theorem paid (b : Field) (t : Nat) (x : Site) :
    4 * count b t x ≤ b x + incoming (count b t) x := by
  induction t with
  | zero => simp [count]
  | succ t ih =>
    have inc := incoming_mono (count_succ_ge b t) x
    change 4 * step b (count b t) x ≤ _
    unfold step enabled
    split <;> omega

theorem balance (b : Field) (t : Nat) (x : Site) :
    state b t x + 4 * count b t x = b x + incoming (count b t) x :=
  Nat.sub_add_cancel (paid b t x)

theorem stable_iff (b : Field) (t : Nat) :
    Stable (state b t) ↔ Stabilizer b (count b t) := by
  constructor
  · intro h x
    have := h x
    have := balance b t x
    omega
  · intro h x
    have := h x
    have := balance b t x
    omega

theorem step_shift (b σ : Field) (T : Nat) (g : Field) :
    step (plus b σ) (plus (count b T) g) =
      plus (count b T) (step (plus (state b T) σ) g) := by
  funext x
  have bal := balance b T x
  simp only [incoming] at bal
  have iff' : enabled (plus b σ) (plus (count b T) g) x ↔
      enabled (plus (state b T) σ) g x := by
    simp only [enabled, plus, incoming]
    omega
  by_cases e : enabled (plus (state b T) σ) g x
  · simp only [step, ite_eq_left (iff'.mpr e), ite_eq_left e, plus, Nat.add_assoc]
  · simp only [step, ite_eq_right (mt iff'.mp e), ite_eq_right e, plus]

/-- The order sandwich is finite-time and also holds in the exploding case.
No stability assumption on the prefix is needed. -/
theorem clocks (b σ : Field) (T n : Nat) (x : Site) :
    count (plus b σ) n x ≤ count b T x + count (plus (state b T) σ) n x ∧
    count b T x + count (plus (state b T) σ) n x ≤ count (plus b σ) (T + n) x := by
  induction n generalizing x with
  | zero =>
    simp only [count, Nat.zero_le, Nat.add_zero, true_and]
    exact count_le (b := b) (c := plus b σ) (fun z => Nat.le_add_right _ _) T x
  | succ n ih =>
    have left := step_mono (b := plus b σ) (c := plus b σ)
      (u := count (plus b σ) n)
      (v := plus (count b T) (count (plus (state b T) σ) n))
      (fun z => Nat.le_refl _) (fun z => (ih z).1) x
    have right := step_mono (b := plus b σ) (c := plus b σ)
      (u := plus (count b T) (count (plus (state b T) σ) n))
      (v := count (plus b σ) (T + n))
      (fun z => Nat.le_refl _) (fun z => (ih z).2) x
    rw [step_shift] at left right
    exact ⟨left, right⟩

theorem infinite_shift (b σ : Field) (T : Nat) (x : Site) :
    InfiniteAt (plus b σ) x ↔ InfiniteAt (plus (state b T) σ) x := by
  constructor
  · intro h k
    obtain ⟨n, hn⟩ := h (count b T x + k)
    exact ⟨n, Nat.le_of_add_le_add_left (Nat.le_trans hn (clocks b σ T n x).1)⟩
  · intro h k
    obtain ⟨n, hn⟩ := h k
    refine ⟨T+n, ?_⟩
    have := (clocks b σ T n x).2
    omega

theorem explosion_shift (b σ : Field) (T : Nat) :
    Explodes (plus b σ) ↔ Explodes (plus (state b T) σ) :=
  ⟨fun h x => (infinite_shift b σ T x).mp (h x),
   fun h x => (infinite_shift b σ T x).mpr (h x)⟩

theorem odometer_shift (b σ : Field) (T : Nat) {u : Field}
    (hu : Odometer (plus (state b T) σ) u) :
    Odometer (plus b σ) (plus (count b T) u) := by
  constructor
  · intro x
    have bal := balance b T x
    have hu' := hu.1 x
    simp only [plus, incoming] at bal hu' ⊢
    omega
  · intro x
    obtain ⟨n, hn⟩ := hu.2 x
    have lower := (clocks b σ T n x).2
    have upper := (clocks b σ T (T+n) x).1
    have := least_action hu.1 (T+n) x
    exact ⟨T+n, by unfold plus at *; omega⟩

private theorem incoming_axial {b : Field} {p q : Nat} (h : Axial b p q) :
    Axial (incoming b) p q := by
  intro x i j
  have he := h (E x) i j
  have hw := h (W x) i j
  have hn := h (N x) i j
  have hs := h (S x) i j
  simp only [incoming, E, W, N, S] at he hw hn hs ⊢
  simp only [show x.1 + i * (p:Int) + 1 = x.1 + 1 + i * (p:Int) by omega,
    show x.1 + i * (p:Int) - 1 = x.1 - 1 + i * (p:Int) by omega,
    show x.2 + j * (q:Int) + 1 = x.2 + 1 + j * (q:Int) by omega,
    show x.2 + j * (q:Int) - 1 = x.2 - 1 + j * (q:Int) by omega, he, hw, hn, hs]

theorem count_axial {b : Field} {p q : Nat} (h : Axial b p q) (t : Nat) :
    Axial (count b t) p q := by
  induction t with
  | zero => exact fun _ _ _ => rfl
  | succ t ih =>
    intro x i j
    simp only [count, step, enabled, h x i j, ih x i j, incoming_axial ih x i j]

theorem state_axial {b : Field} {p q : Nat} (h : Axial b p q) (t : Nat) :
    Axial (state b t) p q := by
  intro x i j
  simp only [state, h x i j, count_axial h t x i j, incoming_axial (count_axial h t) x i j]

private theorem east_path {b u : Field} (hu : Stabilizer b u) {z : Site} (hz : u z = 0)
    (m : Nat) : u (z.1 + (m : Int), z.2) + 1 ≤ 4 ^ m := by
  induction m with
  | zero => simp [hz]
  | succ m ih =>
    let x := (z.1 + (m : Int), z.2)
    have h := hu x
    unfold incoming at h
    change u x + 1 ≤ _ at ih
    rw [Nat.pow_succ]
    have eq : (z.1 + (↑(m+1) : Int), z.2) = E x := by simp [E,x,Int.add_assoc]
    rw [eq]
    omega

private theorem from_zero {b u : Field} (hu : Stabilizer b u) {z : Site} (hz : u z = 0)
    (m n : Nat) : u (z.1 + (m : Int), z.2 + (n : Int)) + 1 ≤ 4 ^ (m+n) := by
  induction n with
  | zero => simpa using east_path hu hz m
  | succ n ih =>
    let x := (z.1 + (m : Int), z.2 + (n : Int))
    have h := hu x
    unfold incoming at h
    change u x + 1 ≤ _ at ih
    rw [← Nat.add_assoc, Nat.pow_succ]
    have eq : (z.1 + (m : Int), z.2 + (↑(n+1) : Int)) = N x :=
      by simp [N,x,Int.add_assoc]
    rw [eq]
    omega

/-- A non-exploding periodic background has a never-fired site. Its
translates are within p+q forward steps of every other class. -/
theorem periodic_bound {b : Field} {p q : Nat} (h : Axial b p q)
    (hp : 0 < p) (hq : 0 < q) (hs : ¬ Explodes b) (t : Nat) (x : Site) :
    count b t x < 4 ^ (p+q) := by
  obtain ⟨u,hu⟩ := odometer_of_not_explodes hs
  obtain ⟨z,hz⟩ := hu.has_zero
  let i := residue (x.1 - z.1) p
  let j := residue (x.2 - z.2) q
  let y : Site := (z.1 + (i:Int), z.2 + (j:Int))
  have hi : i < p := residue_lt _ hp
  have hj : j < q := residue_lt _ hq
  have eq : (y.1 + ((x.1-z.1) / p) * (p:Int), y.2 + ((x.2-z.2) / q) * (q:Int)) = x := by
    have := residue_expand (x.1-z.1) hp
    have := residue_expand (x.2-z.2) hq
    apply Prod.ext <;> simp only [y,i,j] <;> omega
  have per := count_axial h t y ((x.1-z.1) / p) ((x.2-z.2) / q)
  rw [eq] at per
  have h1 := least_action hu.1 t y
  have h2 : u y + 1 ≤ 4 ^ (i+j) := from_zero hu.1 hz i j
  have h3 := Nat.pow_le_pow_right (by decide : 4 > 0) (by omega : i+j ≤ p+q)
  omega

def cells (p q : Nat) : List Site :=
  (List.range p).flatMap (fun i : Nat =>
    (List.range q).map (fun j : Nat => ((i:Int),(j:Int))))

private theorem rep_mem {p q : Nat} (hp : 0 < p) (hq : 0 < q) (x : Site) :
    ((residue x.1 p : Int), (residue x.2 q : Int)) ∈ cells p q := by
  apply List.mem_flatMap.mpr
  refine ⟨residue x.1 p, List.mem_range.mpr (residue_lt _ hp), ?_⟩
  exact List.mem_map.mpr ⟨residue x.2 q, List.mem_range.mpr (residue_lt _ hq), rfl⟩

private def total (l : List Site) (u : Field) := (l.map u).sum

private theorem total_upper (l : List Site) {u : Field} {k : Nat}
    (h : ∀ x, u x ≤ k) : total l u ≤ l.length * k := by
  induction l with
  | nil => simp [total]
  | cons a l ih =>
    have := h a
    simp only [total, List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul] at ih ⊢
    omega

private theorem total_mono (l : List Site) {u v : Field}
    (h : ∀ x, u x ≤ v x) : total l u ≤ total l v := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    simp only [total, List.map_cons, List.sum_cons] at ih ⊢
    exact Nat.add_le_add (h a) ih

private theorem total_strict {l : List Site} {u v : Field}
    (h : ∀ x, u x ≤ v x) {x : Site} (hx : x ∈ l) (hlt : u x < v x) :
    total l u < total l v := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    change u a + total l u < v a + total l v
    rcases List.mem_cons.mp hx with ha | hb
    · subst a
      exact Nat.add_lt_add_of_lt_of_le hlt (total_mono l h)
    · exact Nat.add_lt_add_of_le_of_lt (h a) (ih hb)

private theorem active_total {b : Field} {p q : Nat} (h : Axial b p q)
    (hp : 0 < p) (hq : 0 < q) (t : Nat)
    (ha : ¬ Stabilizer b (count b t)) :
    t ≤ total (cells p q) (count b t) := by
  induction t with
  | zero => exact Nat.zero_le _
  | succ t ih =>
    have prev : ¬ Stabilizer b (count b t) := by
      intro st
      have eq : count b (t+1) = count b t :=
        funext (fun x => Nat.le_antisymm (least_action st _ x) (count_succ_ge _ _ x))
      exact ha (eq.symm ▸ st)
    have ex : ∃ x, enabled b (count b t) x := by
      apply Classical.byContradiction
      intro hn
      apply prev
      intro x
      have : ¬ enabled b (count b t) x := fun he => hn ⟨x,he⟩
      unfold enabled at this
      omega
    obtain ⟨x,hx⟩ := ex
    have grow : count b t x < count b (t+1) x := by
      rw [count,step,ite_eq_left hx]
      exact Nat.lt_succ_self _
    have more := total_strict (count_succ_ge b t) (rep_mem hp hq x)
      (by rw [(count_axial h t).reduce hp hq x, (count_axial h (t+1)).reduce hp hq x]
          exact grow)
    exact Nat.lt_of_le_of_lt (ih prev) more

/-- A coarse finite horizon for the periodic part only. -/
def horizon (p q : Nat) := (cells p q).length * 4 ^ (p+q) + 1

theorem horizon_eq (p q : Nat) : horizon p q = p*q * 4 ^ (p+q) + 1 := by
  simp only [horizon, cells, List.length_flatMap, List.length_map, List.length_range,
    List.map_const', List.sum_replicate_nat]

theorem horizon_correct {b : Field} {p q : Nat} (h : Axial b p q)
    (hp : 0 < p) (hq : 0 < q) :
    Stable (state b (horizon p q)) ↔ ¬ Explodes b := by
  rw [stable_iff]
  constructor
  · intro hs
    exact no_explosion_iff.mpr ⟨_,hs⟩
  · intro hn
    apply Classical.byContradiction
    intro ha
    have lo := active_total h hp hq (horizon p q) ha
    have up := total_upper (cells p q) (fun x =>
      Nat.le_of_lt (periodic_bound h hp hq hn (horizon p q) x))
    exact Nat.not_succ_le_self _ (Nat.le_trans lo up)

/-- The input table here has arbitrary heights. Only missing entries are padded. -/
def raw (a : Input) : Field := fun x =>
  (a.2.2.getD (residue x.1 (width a)) []).getD (residue x.2 (height a)) 0

theorem raw_axial (a : Input) : Axial (raw a) (width a) (height a) := by
  intro x i j
  simp only [raw, residue, Int.add_mul_emod_self_right]

theorem raw_sample {b : Field} {m n : Nat} (h : Axial b (m+1) (n+1)) :
    raw (sample b m n) = b := by
  funext x
  have hi := residue_lt x.1 (Nat.succ_pos m)
  have hj := residue_lt x.2 (Nat.succ_pos n)
  simp only [raw, sample, width, height, List.getD_eq_getElem?_getD,
    List.getElem?_ofFn, hi, hj, ↓reduceDIte, Option.getD_some]
  exact h.reduce (Nat.succ_pos m) (Nat.succ_pos n) x

theorem raw_coverage (b : Field) : RankTwo b ↔ ∃ a : Input, raw a = b := by
  constructor
  · rintro ⟨a,c,hd,h⟩
    have hh := basis_axial (a:=a) (c:=c) h
    have hp : (determinant a c).natAbs > 0 := by unfold determinant; omega
    let m := (determinant a c).natAbs - 1
    have eq : (determinant a c).natAbs = m+1 := by unfold m; omega
    rw [eq] at hh
    exact ⟨sample b m m, raw_sample hh⟩
  · rintro ⟨a,rfl⟩
    exact axial_rank (Nat.succ_pos _) (Nat.succ_pos _) (raw_axial a)

private theorem plus_zero (b : Field) : plus b (fun _ => 0) = b := by
  funext x
  exact Nat.add_zero _

theorem count_add (b : Field) (m n : Nat) :
    count b (m+n) = plus (count b m) (count (state b m) n) := by
  induction n with
  | zero => exact (plus_zero (count b m)).symm
  | succ n ih =>
    rw [← Nat.add_assoc, count, ih, count]
    simpa only [plus_zero] using step_shift b (fun _ => 0) m (count (state b m) n)

theorem state_add (b : Field) (m n : Nat) :
    state b (m+n) = state (state b m) n := by
  funext x
  have a := balance b (m+n) x
  have c := balance b m x
  have d := balance (state b m) n x
  rw [count_add] at a
  simp only [incoming, plus] at a c d
  omega

theorem state_zero (b : Field) : state b 0 = b := by
  funext x
  simp [state, count, incoming]

theorem state_fixed {b : Field} (hb : Stable b) (t : Nat) : state b t = b := by
  have stab : Stabilizer b (count b 0) :=
    (stable_iff b 0).mp (by rwa [state_zero])
  have eq : count b t = count b 0 :=
    funext (fun x => Nat.le_antisymm (least_action stab t x) (Nat.zero_le _))
  calc
    state b t = state b 0 := by unfold state; rw [eq]
    _ = b := state_zero _

/-- Returning to an active state, even in the full plane, forces explosion.
The proof grows one actual count by at least one per period. -/
theorem cycle_explodes {b : Field} {n : Nat} (hn : 0 < n)
    (rep : state b n = b) (active : ¬ Stable b) : Explodes b := by
  have ex : ∃ x, 4 ≤ b x := by
    apply Classical.byContradiction
    intro he
    apply active
    intro x
    have : ¬ 4 ≤ b x := fun h => he ⟨x,h⟩
    omega
  obtain ⟨x,hx⟩ := ex
  have first : count b 1 x = 1 := by
    have e : enabled b (count b 0) x := by
      simpa [enabled, count, incoming]
    rw [count,step,ite_eq_left e]
    rfl
  have atn := count_mono b (show 1 ≤ n from hn) x
  apply propagates (x := x)
  intro k
  induction k with
  | zero => exact ⟨0,Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨t,ht⟩ := ih
    refine ⟨n+t, ?_⟩
    rw [count_add,rep]
    unfold plus
    omega

theorem decode_stable {a : Input} (h : Stable (raw a)) : background a = raw a := by
  funext x
  exact Nat.mod_eq_of_lt (by have := h x; omega : raw a x < 4)

def atRest (a : Input) : Bool :=
  (cells (width a) (height a)).all (fun x => decide (raw a x ≤ 3))

theorem atRest_iff (a : Input) : atRest a = true ↔ Stable (raw a) := by
  simp only [atRest, List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro h x
    have hp : 0 < width a := Nat.succ_pos _
    have hq : 0 < height a := Nat.succ_pos _
    have hr := h _ (rep_mem hp hq x)
    rwa [(raw_axial a).reduce hp hq x] at hr
  · exact fun h x _ => h x

/-- The four incidences are evaluated before reduction of the coordinates. -/
def advance (a : Input) : Input :=
  sample (state (raw a) 1) a.1 a.2.1

theorem advance_correct (a : Input) : raw (advance a) = state (raw a) 1 :=
  raw_sample (state_axial (raw_axial a) _)

/-- Finite-state execution. Early return on a repeated active table merely
accelerates a structural recursion already justified by the horizon bound. -/
def run : Nat → Input → List Input → Option Input
  | 0, a, _ => if atRest a then some a else none
  | n+1, a, seen =>
    if atRest a then some a
    else if a ∈ seen then none
    else run n (advance a) (a :: seen)

private def Earlier (seen : List Input) (a : Input) : Prop :=
  ∀ c ∈ seen, ∃ t, 0 < t ∧ state (raw c) t = raw a

private theorem earlier_succ {a : Input} {seen : List Input} (h : Earlier seen a) :
    Earlier (a :: seen) (advance a) := by
  intro c hc
  rw [advance_correct]
  rcases List.mem_cons.mp hc with he | hm
  · exact ⟨1,by decide, by rw [he]⟩
  · obtain ⟨t,ht,he⟩ := h c hm
    exact ⟨t+1, Nat.succ_pos _, by rw [state_add,he]⟩

private def Conforms (b : Field) (res : Option Input) : Prop :=
  match res with
  | none => ¬ Stable b
  | some a => Stable b ∧ raw a = b

private theorem run_correct (n : Nat) (a : Input) (seen : List Input) (h : Earlier seen a) :
    Conforms (state (raw a) n) (run n a seen) := by
  induction n generalizing a seen with
  | zero =>
    rw [run,state_zero]
    by_cases hr : atRest a = true
    · rw [ite_eq_left hr]
      exact ⟨(atRest_iff a).mp hr,rfl⟩
    · rw [ite_eq_right hr]
      exact mt (atRest_iff a).mpr hr
  | succ n ih =>
    rw [run]
    by_cases hr : atRest a = true
    · have st := (atRest_iff a).mp hr
      rw [ite_eq_left hr,state_fixed st]
      exact ⟨st,rfl⟩
    rw [ite_eq_right hr]
    by_cases hit : a ∈ seen
    · rw [ite_eq_left hit]
      obtain ⟨t,ht,he⟩ := h a hit
      have exp := cycle_explodes ht he (mt (atRest_iff a).mpr hr)
      change ¬ Stable (state (raw a) (n+1))
      intro st
      exact no_explosion_iff.mpr ⟨_,(stable_iff _ _).mp st⟩ exp
    · rw [ite_eq_right hit, Nat.add_comm n 1, state_add, ← advance_correct]
      exact ih _ _ (earlier_succ h)

/-- No additions are passed to this computation. A missing result means the
periodic part already explodes. A successful result is a stable table. -/
def reduce (a : Input) : Option Input :=
  run (horizon (width a) (height a)) a []

theorem reduce_none (a : Input) : reduce a = none ↔ Explodes (raw a) := by
  let t := horizon (width a) (height a)
  have hc : Conforms (state (raw a) t) (reduce a) :=
    run_correct t a [] (by simp [Earlier])
  have he : Stable (state (raw a) t) ↔ ¬ Explodes (raw a) :=
    horizon_correct (raw_axial a) (Nat.succ_pos _) (Nat.succ_pos _)
  cases eq : reduce a with
  | none =>
    rw [eq] at hc
    exact ⟨fun _ => Classical.byContradiction (fun h => hc (he.mpr h)), fun _ => rfl⟩
  | some r =>
    rw [eq] at hc
    exact ⟨fun h => by contradiction, fun h => False.elim (he.mp hc.1 h)⟩

theorem reduce_some {a r : Input} (h : reduce a = some r) :
    Stable (raw r) ∧ background r =
      state (raw a) (horizon (width a) (height a)) := by
  have hc : Conforms (state (raw a) (horizon (width a) (height a))) (reduce a) :=
    run_correct _ a [] (by simp [Earlier])
  rw [h] at hc
  change Stable _ ∧ _ = _ at hc
  have st : Stable (raw r) := hc.2.symm ▸ hc.1
  exact ⟨st, (decode_stable st).trans hc.2⟩

theorem infinite_reduced {a r : Input} (h : reduce a = some r) (σ : Field) (x : Site) :
    InfiniteAt (plus (raw a) σ) x ↔ InfiniteAt (plus (background r) σ) x := by
  rw [(reduce_some h).2]
  exact infinite_shift _ _ _ _

theorem explodes_of_none {a : Input} (h : reduce a = none) (σ : Field) :
    Explodes (plus (raw a) σ) := by
  intro x k
  obtain ⟨t,ht⟩ := (reduce_none a).mp h x k
  exact ⟨t,Nat.le_trans ht
    (count_le (b := raw a) (c := plus (raw a) σ) (fun _ => Nat.le_add_right _ _) t x)⟩

/-- PC-90336 with an arbitrary nonnegative addition, at any fixed site.
The theorem reduces the problem, it does not decide the stable cases. -/
theorem pointwise_reduction (a : Input) (σ : Field) (x : Site) :
    (¬ InfiniteAt (plus (raw a) σ) x) ↔
      ∃ r, reduce a = some r ∧ ¬ InfiniteAt (plus (background r) σ) x := by
  constructor
  · intro hn
    cases h : reduce a with
    | none => exact False.elim (hn (explodes_of_none h σ x))
    | some r => exact ⟨r,rfl,mt (infinite_reduced h σ x).mpr hn⟩
  · rintro ⟨r,h,hs⟩
    exact mt (infinite_reduced h σ x).mp hs

theorem reduced_odometer {a r : Input} (h : reduce a = some r) (σ : Field) {u : Field}
    (hu : Odometer (plus (background r) σ) u) :
    Odometer (plus (raw a) σ)
      (plus (count (raw a) (horizon (width a) (height a))) u) := by
  rw [(reduce_some h).2] at hu
  exact odometer_shift _ _ _ hu

/-- An addition is lifted from the very same list, with no background-dependent
change to its support or multiplicities. -/
theorem deposit_plus (b : Field) (xs : List (Site × Nat)) :
    deposit b xs = plus b (deposit (fun _ => 0) xs) := by
  induction xs with
  | nil => exact (plus_zero b).symm
  | cons a xs ih =>
    obtain ⟨x,m⟩ := a
    rw [deposit,deposit,ih]
    funext y
    simp only [add,plus,Nat.add_assoc]

/-- The nonnegative finite-list question of PC-90336. -/
theorem pc_reduction (a : Input) (xs : List (Site × Nat)) :
    (¬ InfiniteAt (deposit (raw a) xs) O) ↔
      ∃ r, reduce a = some r ∧ ¬ InfiniteAt (deposit (background r) xs) O := by
  simp only [deposit_plus (raw a) xs, fun r => deposit_plus (background r) xs]
  exact pointwise_reduction _ _ _

/-- Uniform boundedness in the positive branch. No bound on the number of
distinct sites that fire is assumed or asserted. -/
theorem pc_uniform (a : Input) (xs : List (Site × Nat)) :
    (¬ InfiniteAt (deposit (raw a) xs) O) ↔
      ∃ B, ∀ x t, count (deposit (raw a) xs) t x ≤ B := by
  constructor
  · intro hn
    obtain ⟨r,hr,hf⟩ := (pc_reduction a xs).mp hn
    obtain ⟨K,hK⟩ := bounded_of_list (background_stable r) xs (fun he => hf (he O))
    have no : ¬ Explodes (raw a) := by
      intro he
      have := (reduce_none a).mpr he
      rw [hr] at this
      contradiction
    let T := horizon (width a) (height a)
    refine ⟨4 ^ (width a + height a) + K, ?_⟩
    intro x t
    have low := (clocks (raw a) (deposit (fun _ => 0) xs) T t x).1
    have per := periodic_bound (raw_axial a) (Nat.succ_pos _) (Nat.succ_pos _) no T x
    have saved := hK x t
    rw [deposit_plus, (reduce_some hr).2] at saved
    rw [deposit_plus (raw a) xs]
    exact Nat.le_trans low (Nat.add_le_add (Nat.le_of_lt per) saved)
  · rintro ⟨B,hB⟩ inf
    obtain ⟨t,ht⟩ := inf (B+1)
    exact Nat.not_succ_le_self B (Nat.le_trans ht (hB O t))

end Arena.Torus
