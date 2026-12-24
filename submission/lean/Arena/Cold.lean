import Arena.Input
import Arena.Transfer

/-!
# A cold line absorbs every finite mass

The correcting potential for one grain is constant below the source row,
linear between that row and a fresh cold row, and zero above it. The discrete
second difference is minus one on the source row and plus one on the chosen
row. The final stabilization is pointwise. No assertion is made about finite
total work.
-/
namespace Arena

def ColdRow (b : Field) : Prop := ∃ j : Int, ∀ i : Int, b (i,j) ≤ 2
def ColdCol (b : Field) : Prop := ∃ i : Int, ∀ j : Int, b (i,j) ≤ 2

/-- Potential with slope -1 between the two specified rows. -/
def hinge (lo hi : Int) : Field := fun x => (hi - max lo x.2).toNat

theorem hinge_laplace (lo hi : Int) (h : lo < hi) (x : Site) :
    incoming (hinge lo hi) x + (if x.2 = lo then 1 else 0) =
      4 * hinge lo hi x + (if x.2 = hi then 1 else 0) := by
  simp only [incoming, hinge, E, W, N, S]
  split <;> split <;> omega

private theorem incoming_sum (v w : Field) (x : Site) :
    incoming (fun y => v y + w y) x = incoming v x + incoming w x := by
  simp only [incoming]
  omega

/-- The auxiliary potential p can describe an equivalent periodic background.
Only upper bounds on its residual heights are required. The residual may
therefore be negative. -/
def SpareRows (b p : Field) : Prop :=
  ∀ r : Int, ∃ z : Int, r < z ∧ ∀ i : Int, b (i,z) + incoming p (i,z) ≤ 4 * p (i,z) + 2

/-- For each mass there is a bounded nonnegative correction which vanishes
above some row. The original potential need not be bounded. -/
theorem SpareRows.stabilize {b p : Field} (cold : SpareRows b p) (hp : Stabilizer b p)
    (m : Nat) :
    ∃ (v : Field) (r : Int) (M : Nat), 0 ≤ r ∧ (∀ x, v x ≤ M) ∧
      (∀ x, r ≤ x.2 → v x = 0) ∧ Stabilizer (add b O m) (fun x => p x + v x) := by
  induction m with
  | zero =>
    refine ⟨fun _ => 0, 0, 0, by omega, by simp, by simp, ?_⟩
    intro x
    simpa [add] using hp x
  | succ m ih =>
    obtain ⟨v, r, M, hr, bound, van, old⟩ := ih
    obtain ⟨z, hz, spare⟩ := cold r
    let w := hinge 0 z
    refine ⟨fun x => v x + w x, z, M + z.toNat, by omega, ?_, ?_, ?_⟩
    · intro x
      have := bound x
      simp only [w, hinge]
      omega
    · intro x hx
      simp only [w, hinge, van x (by omega)]
      omega
    · intro x
      have lap : incoming w x + (if x.2 = 0 then 1 else 0) =
          4 * w x + (if x.2 = z then 1 else 0) := hinge_laplace 0 z (by omega) x
      simp only [incoming_sum]
      by_cases last : x.2 = z
      · have hx : x = (x.1,z) := Prod.ext rfl last
        have fresh : incoming v x = 0 := by
          unfold incoming
          rw [van (E x) (by unfold E; omega), van (W x) (by unfold W; omega),
            van (N x) (by unfold N; omega), van (S x) (by unfold S; omega)]
        have slack : b x + incoming p x ≤ 4 * p x + 2 := by rw [hx]; exact spare x.1
        have notO : x ≠ O := by intro e; rw [e] at last; unfold O at last; omega
        rw [add, ite_eq_right notO]
        rw [ite_eq_left last] at lap
        omega
      · have prior := old x
        simp only [incoming_sum] at prior
        rw [ite_eq_right last] at lap
        have more : add b O (m+1) x ≤ add b O m x + (if x.2 = 0 then 1 else 0) := by
          by_cases h : x = O
          · subst x; simp [add, O, Nat.add_assoc]
          · simp [add, h]
        omega

private theorem higher_multiple (r base : Int) (q : Nat) (hq : 0 < q) :
    ∃ j : Int, r < base + j * (q : Int) := by
  let k := (r - base).toNat + 1
  have h : k ≤ k * q := Nat.le_mul_of_pos_right k hq
  refine ⟨k, ?_⟩
  rw [← Int.natCast_mul]
  unfold k at *
  omega

theorem ColdRow.spare {b : Field} {p q : Nat} (h : ColdRow b)
    (period : Axial b p q) (hq : 0 < q) : SpareRows b (fun _ => 0) := by
  obtain ⟨y, hy⟩ := h
  intro r
  obtain ⟨j, hj⟩ := higher_multiple r y q hq
  refine ⟨_, hj, ?_⟩
  intro i
  have eq := period (i,y) 0 j
  simp only [Int.zero_mul, Int.add_zero] at eq
  simpa only [incoming, eq, Nat.add_zero, Nat.mul_zero, Nat.zero_add] using hy i

theorem ColdRow.bounded {b : Field} {p q : Nat} (h : ColdRow b) (stable : Stable b)
    (period : Axial b p q) (hq : 0 < q) (m : Nat) :
    ∃ u : Field, Stabilizer (add b O m) u ∧ ∃ M, ∀ x, u x ≤ M := by
  have init : Stabilizer b (fun _ => 0) := by
    intro x
    simpa [incoming] using stable x
  obtain ⟨v, _, M, _, bound, _, finish⟩ := (h.spare period hq).stabilize init m
  exact ⟨v, by simpa using finish, M, bound⟩

theorem ColdRow.not_explosive {b : Field} {p q : Nat} (h : ColdRow b) (stable : Stable b)
    (period : Axial b p q) (hq : 0 < q) : ¬ Explosive b := by
  rintro ⟨m, _, hm⟩
  obtain ⟨v, hv, _⟩ := h.bounded stable period hq m
  exact no_explosion_iff.mpr ⟨v, hv⟩ hm

/-- Reflection in the diagonal, exchanging rows and columns. -/
def reflect (b : Field) : Field := fun x => b (x.2, x.1)

theorem Stabilizer.reflect {b u : Field} (h : Stabilizer b u) :
    Stabilizer (Arena.reflect b) (Arena.reflect u) := by
  intro x
  have hx := h (x.2, x.1)
  simp only [Arena.reflect, incoming, E, W, N, S] at hx ⊢
  omega

theorem Axial.reflect {b : Field} {p q : Nat} (h : Axial b p q) : Axial (Arena.reflect b) q p :=
  fun x i j => h (x.2, x.1) j i

theorem reflect_add (b : Field) (m : Nat) : reflect (add b O m) = add (reflect b) O m := by
  funext x
  simp only [reflect, add, O, Prod.ext_iff, and_comm]

theorem ColdCol.bounded {b : Field} {p q : Nat} (h : ColdCol b) (stable : Stable b)
    (period : Axial b p q) (hp : 0 < p) (m : Nat) :
    ∃ u : Field, Stabilizer (add b O m) u ∧ ∃ M, ∀ x, u x ≤ M := by
  have row : ColdRow (reflect b) := h
  have st : Stable (reflect b) := fun x => stable (x.2, x.1)
  obtain ⟨v, hv, M, bound⟩ := row.bounded st period.reflect hp m
  have hh := hv.reflect
  rw [reflect_add] at hh
  exact ⟨reflect v, hh, M, fun x => bound (x.2, x.1)⟩

theorem ColdCol.not_explosive {b : Field} {p q : Nat} (h : ColdCol b) (stable : Stable b)
    (period : Axial b p q) (hp : 0 < p) : ¬ Explosive b := by
  rintro ⟨m, _, hm⟩
  obtain ⟨v, hv, _⟩ := h.bounded stable period hp m
  exact no_explosion_iff.mpr ⟨v, hv⟩ hm

/-! ## Propagation when every height is at least two -/

private theorem fillInterval (r : Nat) (P : Int → Prop) (s : Int) (hs : s.natAbs ≤ r)
    (base : P s) (step : ∀ i : Int, i.natAbs ≤ r → P (i+1) ∨ P (i-1) → P i)
    (i : Int) (hi : i.natAbs ≤ r) : P i := by
  have forward (n : Nat) : (s + n).natAbs ≤ r → P (s + n) := by
    induction n with
    | zero => intro _; simpa using base
    | succ n ih =>
      intro hn
      apply step _ hn
      right
      rw [show s + (↑(n+1) : Int) - 1 = s + n by omega]
      exact ih (by omega)
  have backward (n : Nat) : (s - n).natAbs ≤ r → P (s - n) := by
    induction n with
    | zero => intro _; simpa using base
    | succ n ih =>
      intro hn
      apply step _ hn
      left
      rw [show s - (↑(n+1) : Int) + 1 = s - n by omega]
      exact ih (by omega)
  by_cases order : s ≤ i
  · have := forward (i-s).toNat
    rw [show s + (↑(i-s).toNat : Int) = i by omega] at this
    exact this hi
  · have := backward (s-i).toNat
    rw [show s - (↑(s-i).toNat : Int) = i by omega] at this
    exact this hi

private theorem alongAxis (P : Int → Prop) (base : P 0)
    (next : ∀ i, P i → P (i+1) ∧ P (i-1)) (j : Int) : P j :=
  site_induction (fun x => P x.1) (a := O) base
    (fun _ hx => ⟨(next _ hx).1, (next _ hx).2, hx, hx⟩) (j,0)

/-- Every position of the new interval has a fired neighbour across the side.
A height-three seed starts the interval. Each further site then has a second
fired neighbour along the interval. -/
private theorem fillRow {b u : Field} (high : ∀ x, 2 ≤ b x) (stable : Stabilizer b u)
    (r : Nat) (j : Int) (seed : ∃ s : Int, s.natAbs ≤ r ∧ 3 ≤ b (s,j))
    (side : ∀ i : Int, i.natAbs ≤ r → 0 < u (i,j+1) ∨ 0 < u (i,j-1)) :
    ∀ i : Int, i.natAbs ≤ r → 0 < u (i,j) := by
  obtain ⟨s, hs, hot⟩ := seed
  have pos : 0 < u (s,j) := by
    have h := stable (s,j)
    have vert := side s hs
    simp only [incoming, N, S] at h
    omega
  apply fillInterval r (fun i => 0 < u (i,j)) s hs pos
  intro i hi horiz
  have h := stable (i,j)
  have own := high (i,j)
  have vert := side i hi
  simp only [incoming, E, W, N, S] at h
  omega

def HotRows (b : Field) (r : Nat) : Prop :=
  ∀ j : Int, ∃ i : Int, i.natAbs ≤ r ∧ 3 ≤ b (i,j)

def HotCols (b : Field) (r : Nat) : Prop :=
  ∀ i : Int, ∃ j : Int, j.natAbs ≤ r ∧ 3 ≤ b (i,j)

/-- An initially filled *horizontal segment* already forces every site to
fire. Expand it first into an infinite vertical strip and then column by
column, using only finite intervals for each individual target. -/
theorem hot_spread {b u : Field} {r : Nat} (high : ∀ x, 2 ≤ b x)
    (rows : HotRows b r) (cols : HotCols b r) (stable : Stabilizer b u)
    (base : ∀ i : Int, i.natAbs ≤ r → 0 < u (i,0)) : ∀ x, 0 < u x := by
  have strip (j : Int) : ∀ i : Int, i.natAbs ≤ r → 0 < u (i,j) := by
    apply alongAxis (fun j => ∀ i : Int, i.natAbs ≤ r → 0 < u (i,j)) base _ j
    intro k hk
    constructor
    · apply fillRow high stable r (k+1) (rows _)
      exact fun i hi => Or.inr (by simpa using hk i hi)
    · apply fillRow high stable r (k-1) (rows _)
      exact fun i hi => Or.inl (by simpa using hk i hi)
  have fill (i : Int) (side : ∀ j : Int, 0 < u (i+1,j) ∨ 0 < u (i-1,j))
      (j : Int) : 0 < u (i,j) := by
    let k := max r j.natAbs
    have seed : ∃ s : Int, s.natAbs ≤ k ∧ 3 ≤ reflect b (s,i) := by
      obtain ⟨s, hs, h⟩ := cols i
      exact ⟨s, Nat.le_trans hs (Nat.le_max_left _ _), h⟩
    exact fillRow (b := reflect b) (fun x => high (x.2, x.1)) stable.reflect k i seed
      (fun a _ => side a) j (Nat.le_max_right _ _)
  have allCols (i : Int) : ∀ j : Int, 0 < u (i,j) := by
    apply alongAxis (fun i => ∀ j : Int, 0 < u (i,j))
      (fun j => strip j 0 (by simp)) _ i
    intro k hk
    constructor
    · exact fill (k+1) (fun j => Or.inr (by simpa using hk j))
    · exact fill (k-1) (fun j => Or.inl (by simpa using hk j))
  exact fun x => allCols x.1 x.2

/-- This affirmative test does not require periodicity or an a priori bound
on the number of firings. -/
theorem hot_explosive {b : Field} {r : Nat} (high : ∀ x, 2 ≤ b x)
    (rows : HotRows b r) (cols : HotCols b r) : Explosive b := by
  obtain ⟨m, hm, force⟩ := positive_box b r
  refine ⟨m, hm, ?_⟩
  apply Classical.byContradiction
  intro no
  obtain ⟨u, hu⟩ := odometer_of_not_explodes no
  obtain ⟨z, hz⟩ := hu.has_zero
  have ub : Stabilizer b u := by
    intro x
    have := hu.1 x
    unfold add at this
    omega
  have seed (i : Int) (hi : i.natAbs ≤ r) : 0 < u (i,0) :=
    force u hu.1 (i,0) hi (by simp)
  have := hot_spread high rows cols ub seed z
  omega

private theorem hot_of_no_cold {b : Field} {p q : Nat} (period : Axial b p q)
    (hp : 0 < p) (nrow : ¬ ColdRow b) (r : Nat) (hr : p ≤ r) : HotRows b r := by
  intro j
  have hot : ∃ i : Int, 3 ≤ b (i,j) := by
    apply Classical.byContradiction
    intro h
    apply nrow
    refine ⟨j, ?_⟩
    intro i
    have hn : ¬ 3 ≤ b (i,j) := fun hi => h ⟨_, hi⟩
    omega
  obtain ⟨i, hi⟩ := hot
  have eq := period (residue i p, j) (i / p) 0
  simp only [residue_expand i hp, Int.zero_mul, Int.add_zero] at eq
  have small := residue_lt i hp
  exact ⟨residue i p, by omega, by rwa [← eq]⟩

/-- Complete answer on the promised class of stable periodic backgrounds
whose heights are all at least two. -/
theorem high_iff {b : Field} {p q : Nat} (stable : Stable b) (period : Axial b p q)
    (hp : 0 < p) (hq : 0 < q) (high : ∀ x, 2 ≤ b x) :
    Explosive b ↔ ¬ ColdRow b ∧ ¬ ColdCol b := by
  constructor
  · intro ex
    exact ⟨fun h => h.not_explosive stable period hq ex,
      fun h => h.not_explosive stable period hp ex⟩
  · rintro ⟨nr, nc⟩
    exact hot_explosive high
      (hot_of_no_cold period hp nr (max p q) (Nat.le_max_left _ _))
      (hot_of_no_cold period.reflect hq nc (max p q) (Nat.le_max_right _ _))

/-! ## Total finite scans, with an explicit inconclusive value -/

def hasColdRow (b : Field) (p q : Nat) : Bool :=
  (List.range q).any fun j => (List.range p).all fun i => decide (b (i,j) ≤ 2)

theorem hasColdRow_iff {b : Field} {p q : Nat} (h : Axial b p q) (hp : 0 < p) (hq : 0 < q) :
    hasColdRow b p q = true ↔ ColdRow b := by
  simp only [hasColdRow, List.any_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨j, _, hj⟩
    refine ⟨j, ?_⟩
    intro i
    have eq := h (residue i p, j) (i / p) 0
    simp only [residue_expand i hp, Int.zero_mul, Int.add_zero] at eq
    rw [eq]
    exact hj _ (residue_lt i hp)
  · rintro ⟨j, hj⟩
    refine ⟨_, residue_lt j hq, ?_⟩
    intro i _
    have eq := h (i, residue j q) 0 (j / q)
    simp only [residue_expand j hq, Int.zero_mul, Int.add_zero] at eq
    rw [← eq]
    exact hj i

def allHigh (b : Field) (p q : Nat) : Bool :=
  (List.range q).all fun j => (List.range p).all fun i => decide (2 ≤ b (i,j))

theorem allHigh_iff {b : Field} {p q : Nat} (h : Axial b p q) (hp : 0 < p) (hq : 0 < q) :
    allHigh b p q = true ↔ ∀ x, 2 ≤ b x := by
  simp only [allHigh, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · intro test x
    rw [← h.reduce hp hq x]
    exact test _ (residue_lt _ hq) _ (residue_lt _ hp)
  · exact fun high _ _ _ _ => high _

def hasColdLine (a : Input) : Bool :=
  hasColdRow (background a) (width a) (height a) ||
  hasColdRow (reflect (background a)) (height a) (width a)

theorem hasColdLine_iff (a : Input) :
    hasColdLine a = true ↔ ColdRow (background a) ∨ ColdCol (background a) := by
  rw [hasColdLine, Bool.or_eq_true,
    hasColdRow_iff (background_axial a) (Nat.succ_pos _) (Nat.succ_pos _),
    hasColdRow_iff (background_axial a).reflect (Nat.succ_pos _) (Nat.succ_pos _)]
  rfl

/-- A terminating classifier on all encodings. `none` reports precisely the
remaining case of low sites and no cold line. -/
def classifyHigh (a : Input) : Option Bool :=
  if hasColdLine a then some false
  else if allHigh (background a) (width a) (height a) then some true
  else none

theorem classifyHigh_sound {a : Input} {r : Bool} (h : classifyHigh a = some r) :
    Explosive (background a) ↔ r = true := by
  unfold classifyHigh at h
  split at h
  · rename_i cold
    have no : ¬ Explosive (background a) := by
      rcases (hasColdLine_iff a).mp cold with row | col
      · exact row.not_explosive (background_stable a) (background_axial a) (Nat.succ_pos _)
      · exact col.not_explosive (background_stable a) (background_axial a) (Nat.succ_pos _)
    cases h
    simp [no]
  · rename_i hot
    split at h
    · rename_i high
      have no := mt (hasColdLine_iff a).mpr hot
      have yes := (high_iff (background_stable a) (background_axial a)
        (Nat.succ_pos _) (Nat.succ_pos _)
        ((allHigh_iff (background_axial a) (Nat.succ_pos _) (Nat.succ_pos _)).mp high)).mpr
          ⟨fun row => no (.inl row), fun col => no (.inr col)⟩
      cases h
      simp [yes]
    · contradiction

theorem classifyHigh_coverage (a : Input) :
    (classifyHigh a).isSome = true ↔
      (ColdRow (background a) ∨ ColdCol (background a)) ∨ (∀ x, 2 ≤ background a x) := by
  rw [← hasColdLine_iff,
    ← allHigh_iff (background_axial a) (Nat.succ_pos _) (Nat.succ_pos _)]
  unfold classifyHigh
  split <;> simp_all

theorem classifyHigh_total_on_high {a : Input} (h : ∀ x, 2 ≤ background a x) :
    ∃ r : Bool, classifyHigh a = some r ∧ (Explosive (background a) ↔ r = true) := by
  have hit := (classifyHigh_coverage a).mpr (.inr h)
  cases out : classifyHigh a with
  | none => rw [out] at hit; contradiction
  | some r => exact ⟨r, rfl, classifyHigh_sound out⟩

end Arena
