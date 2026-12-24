import Arena.Forts

/-!
# A finite half-plane test for a specified integral normal

Partial offers are described by one integral label per residue. A sufficiently
large gap between the occupied levels separates a nonempty family of residues
from the rest. The four physical incidences are tested separately, even in a
one-row or one-column quotient.
-/
namespace Arena

def projection (n x : Site) : Int := n.1*x.1 + n.2*x.2

def HalfFort (b : Field) (n : Site) : Prop :=
  ∃ (F : Region) (c : Int), Fort b F ∧ ∀ x, F x = true → c ≤ projection n x

def badEdge (n : Site) (a e : Nat) (f : Field) (x : Site) : Field :=
  fun y => if (f y : Int) ≤ f x + (a : Int) * (projection n y - projection n x) + e
    then 0 else 1

def Offers (b : Field) (n : Site) (a e L : Nat) (f : Field) : Prop :=
  (∃ x, f x = 0) ∧
    ∀ x, f x < L → b x + incoming (badEdge n a e f x) x ≤ 3

private theorem lower_incoming {f g : Field} {x : Site}
    (h : ∀ y, Adj x y → f y ≤ g y) : incoming f x ≤ incoming g x :=
  Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (h (E x) (.inl rfl))
    (h (W x) (.inr (.inl rfl)))) (h (N x) (.inr (.inr (.inl rfl)))))
      (h (S x) (.inr (.inr (.inr rfl))))

theorem projection_shift (n x z : Site) :
    projection n (shift x z) = projection n x + projection n z := by
  simp only [projection, shift, Int.mul_add]
  omega

theorem projection_step (n : Site) {x y : Site} (h : Adj x y) :
    projection n y - projection n x ≤ (radius n : Int) := by
  rcases h with rfl | rfl | rfl | rfl <;>
    simp only [E, W, N, S, projection, radius, Int.mul_add, Int.mul_sub, Int.mul_one] <;> omega

/-- Take the lowest projection over a nonempty fort. Values on its complement
are sent to the cutoff. The inequalities only need to hold below the cutoff. -/
theorem HalfFort.offers {b : Field} {n : Site} (fort : HalfFort b n) (L : Nat) :
    ∃ f, Offers b n 1 0 L f := by
  obtain ⟨F, c, ⟨⟨z, hz⟩, quota⟩, lower⟩ := fort
  obtain ⟨k, hk, low⟩ := min_at (fun x => F x = true)
    (fun x => (projection n x - c).toNat) z hz
  have least (x : Site) (hx : F x = true) : projection n k ≤ projection n x := by
    have := low x hx
    have := lower k hk
    have := lower x hx
    omega
  let f : Field := fun x => if F x then (projection n x - projection n k).toNat else L
  refine ⟨f, ⟨k, by simp [f, hk]⟩, ?_⟩
  intro x hx
  have fx : F x = true := by
    by_cases test : F x = true
    · exact test
    · simp [f, test] at hx
  apply Nat.le_trans _ (quota x fx)
  apply Nat.add_le_add_left
  apply lower_incoming
  intro y _
  by_cases fy : F y = true
  · have := least x fx
    have := least y fy
    simp only [badEdge, outside, f, fx, fy, ↓reduceIte, Int.natCast_one, Int.one_mul]
    split <;> omega
  · simp only [badEdge, outside, ite_eq_right fy]
    split <;> omega

private theorem move_move (p q : Nat) (i j x : Site) :
    moveBy p q i (moveBy p q j x) = moveBy p q (shift j i) x := by
  simp only [moveBy, shift, Int.add_mul, Int.add_assoc]

/-- Take the lowest available label on each orbit, retaining projections
and quotas by translating the four physical neighbours together. -/
theorem Offers.periodic {b f : Field} {n : Site} {p q a e L : Nat}
    (off : Offers b n a e L f) (period : Axial b p q) :
    ∃ g, Axial g p q ∧ Offers b n a e L g := by
  have ex (x : Site) := min_at (fun _ : Site => True) (fun i => f (moveBy p q i x)) O trivial
  obtain ⟨choice, got⟩ := Classical.axiomOfChoice ex
  let g : Field := fun x => f (moveBy p q (choice x) x)
  have low (x i : Site) : g x ≤ f (moveBy p q i x) := (got x).2 i trivial
  have per : Axial g p q := by
    intro x i j
    let d : Site := (i,j)
    change g (moveBy p q d x) = g x
    apply Nat.le_antisymm
    · have h := low (moveBy p q d x) ((choice x).1-i,(choice x).2-j)
      rw [move_move, show shift d ((choice x).1-i,(choice x).2-j) = choice x by
          apply Prod.ext <;> simp only [shift, d] <;> omega] at h
      exact h
    · have h := low x (shift d (choice (moveBy p q d x)))
      rw [← move_move] at h
      exact h
  refine ⟨g, per, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := off.1
    have h := low x O
    simp [moveBy, O, hx] at h
    exact ⟨x, h⟩
  · intro x hx
    let i := choice x
    let d : Site := (i.1 * (p : Int), i.2 * (q : Int))
    have eq : g x = f (shift x d) := rfl
    have quota := off.2 (shift x d) (eq ▸ hx)
    rw [period.period i.1 i.2, ← shift_inc] at quota
    apply Nat.le_trans _ quota
    apply Nat.add_le_add_left
    apply lower_incoming
    intro y _
    have le : g y ≤ f (shift y d) := low y i
    simp only [badEdge, projection_shift, eq, Int.add_sub_add_right]
    split <;> split <;> omega

theorem Offers.cap {b f : Field} {n : Site} {a e L : Nat}
    (h : Offers b n a e L f) : Offers b n a e L (fun x => min (f x) L) := by
  obtain ⟨x, hx⟩ := h.1
  refine ⟨⟨x, by simp [hx]⟩, ?_⟩
  intro y hy
  change min (f y) L < L at hy
  have sm : f y < L := by omega
  apply Nat.le_trans _ (h.2 y sm)
  apply Nat.add_le_add_left
  apply lower_incoming
  intro z _
  simp only [badEdge, Nat.min_eq_left (Nat.le_of_lt sm)]
  split <;> split <;> omega

def residuesBox (p q : Nat) : List Site :=
  (List.range p).flatMap fun (i : Nat) => (List.range q).map fun (j : Nat) => ((i : Int), (j : Int))

def repOf (p q : Nat) (x : Site) : Site := (residue x.1 p, residue x.2 q)

theorem repOf_mem {p q : Nat} (hp : 0 < p) (hq : 0 < q) (x : Site) :
    repOf p q x ∈ residuesBox p q :=
  List.mem_flatMap.mpr ⟨_, List.mem_range.mpr (residue_lt _ hp),
    List.mem_map.mpr ⟨_, List.mem_range.mpr (residue_lt _ hq), rfl⟩⟩

theorem missing_label {f : Field} {p q : Nat} (h : Axial f p q)
    (hp : 0 < p) (hq : 0 < q) :
    ∃ k : Nat, k ≤ (residuesBox p q).length ∧ ∀ x, f x ≠ k := by
  let xs := residuesBox p q
  apply Classical.byContradiction
  intro no
  have cover : List.range (xs.length+1) ⊆ xs.map f := by
    intro i hi
    have hit : ∃ x, f x = i := by
      apply Classical.byContradiction
      intro notHit
      exact no ⟨i, Nat.le_of_lt_succ (List.mem_range.mp hi), fun x e => notHit ⟨x,e⟩⟩
    obtain ⟨x, hx⟩ := hit
    exact List.mem_map.mpr ⟨_, repOf_mem hp hq x, (h.reduce hp hq x).trans hx⟩
  have := List.Nodup.length_le_of_subset List.nodup_range cover
  simp at this
  omega

def offerLimit (p q : Nat) (n : Site) : Nat := ((residuesBox p q).length + 1) * (radius n + 1)

/-- A vacant block of width larger than every one-step projection separates
the low levels from the rest. The levels below that block form a nonempty
closed offer, giving the fort cut out by their per-residue thresholds. -/
theorem Offers.halfFort {b f : Field} {n : Site} {p q : Nat}
    (h : Offers b n 1 0 (offerLimit p q n) f) (per : Axial f p q)
    (hp : 0 < p) (hq : 0 < q) : HalfFort b n := by
  let d := radius n + 1
  have hd : 0 < d := Nat.succ_pos _
  have periodic : Axial (fun x => f x / d) p q := by
    intro x i j
    exact congrArg (fun a => a / d) (per x i j)
  obtain ⟨k, hk, gap⟩ := missing_label periodic hp hq
  obtain ⟨a, ha⟩ := h.1
  have pos : 0 < k := by
    have hn := gap a
    simp [ha] at hn
    omega
  have bound : k*d ≤ offerLimit p q n :=
    Nat.mul_le_mul_right d (Nat.le_trans hk (Nat.le_succ _))
  let F : Region := fun x => decide (f x < k*d ∧ (f x : Int) + projection n a ≤ projection n x)
  have iffF (x : Site) : F x = true ↔ f x < k*d ∧ (f x : Int) + projection n a ≤ projection n x :=
    by simp [F]
  have base : F a = true := (iffF a).mpr ⟨ha ▸ Nat.mul_pos pos hd, by simp [ha]⟩
  refine ⟨F, projection n a, ⟨⟨a, base⟩, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨sm, bx⟩ := (iffF x).mp hx
    apply Nat.le_trans _ (h.2 x (Nat.lt_of_lt_of_le sm bound))
    apply Nat.add_le_add_left
    apply lower_incoming
    intro y edge
    simp only [badEdge, Int.natCast_one, Int.one_mul, Int.natCast_zero, Int.add_zero]
    split
    · rename_i step
      have delta := projection_step n edge
      have high : f y < (k+1)*d := by
        rw [Nat.succ_mul]
        have : radius n < d := Nat.lt_succ_self _
        omega
      have qy := (Nat.div_lt_iff_lt_mul hd).mpr high
      have miss := gap y
      have below : f y < k*d := (Nat.div_lt_iff_lt_mul hd).mp (by omega)
      have iy := (iffF y).mpr ⟨below, by omega⟩
      simp [outside, iy]
    · unfold outside
      split <;> omega
  · intro x hx
    have := ((iffF x).mp hx).2
    omega

/-! ## Total finite search for a given normal -/

def labelTables (L : Nat) : List Site → List Field
  | [] => [fun _ => 0]
  | x :: xs => (labelTables L xs).flatMap fun f =>
      (List.range (L+1)).map fun k => fun y => if y = x then k else f y

theorem table_exists (v : Field) (L : Nat) (xs : List Site) :
    ∃ f ∈ labelTables L xs, ∀ x ∈ xs, f x = min (v x) L := by
  induction xs with
  | nil => exact ⟨fun _ => 0, by simp [labelTables], by simp⟩
  | cons x xs ih =>
    obtain ⟨f, mem, val⟩ := ih
    let k := min (v x) L
    refine ⟨fun y => if y = x then k else f y, ?_, ?_⟩
    · rw [labelTables]
      exact List.mem_flatMap.mpr ⟨f, mem, List.mem_map.mpr
        ⟨k, List.mem_range.mpr (by unfold k; omega), rfl⟩⟩
    · intro y hy
      by_cases eq : y = x
      · subst y; simp [k]
      · simp [eq, val y ((List.mem_cons.mp hy).resolve_left eq)]

def periodicLabels (p q : Nat) (f : Field) : Field := fun x => f (repOf p q x)

theorem periodicLabels_axial (p q : Nat) (f : Field) : Axial (periodicLabels p q f) p q := by
  intro x i j
  simp only [periodicLabels, repOf, residue, Int.add_mul_emod_self_right]

def inspectOffers (b : Field) (p q : Nat) (n : Site) (f : Field) : Bool :=
  let xs := residuesBox p q
  (xs.any fun x => decide (f x = 0)) &&
    (xs.all fun x => decide (f x < offerLimit p q n →
      b x + incoming (badEdge n 1 0 f x) x ≤ 3))

private theorem badMove {p q : Nat} {f : Field} (per : Axial f p q)
    (n i x : Site) :
    incoming (badEdge n 1 0 f (moveBy p q i x)) (moveBy p q i x) =
      incoming (badEdge n 1 0 f x) x := by
  let z : Site := (i.1 * (p : Int), i.2 * (q : Int))
  have h (y : Site) : f (shift y z) = f y := per y i.1 i.2
  change incoming (badEdge n 1 0 f (shift x z)) (shift x z) = _
  rw [← shift_inc]
  simp only [incoming, badEdge, h, projection_shift, Int.add_sub_add_right]

theorem inspectOffers_spec {b f : Field} {p q : Nat} (per : Axial b p q)
    (perF : Axial f p q) (hp : 0 < p) (hq : 0 < q) (n : Site) :
    inspectOffers b p q n f = true ↔ Offers b n 1 0 (offerLimit p q n) f := by
  simp only [inspectOffers, Bool.and_eq_true, List.any_eq_true, List.all_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨⟨z, _, hz⟩, h⟩
    refine ⟨⟨z, hz⟩, ?_⟩
    intro x hx
    have eq := badMove perF n (x.1 / p,x.2 / q) (repOf p q x)
    simp only [moveBy, repOf, residue_expand _ hp, residue_expand _ hq] at eq
    rw [eq, ← per.reduce hp hq x]
    exact h _ (repOf_mem hp hq x) ((perF.reduce hp hq x).symm ▸ hx)
  · rintro ⟨⟨z, hz⟩, h⟩
    exact ⟨⟨_, repOf_mem hp hq z, (perF.reduce hp hq z).trans hz⟩, fun x _ => h x⟩

def hasHalfFort (b : Field) (p q : Nat) (n : Site) : Bool :=
  (labelTables (offerLimit p q n) (residuesBox p q)).any fun v =>
    inspectOffers b p q n (periodicLabels p q v)

theorem hasHalfFort_iff {b : Field} {p q : Nat} (per : Axial b p q)
    (hp : 0 < p) (hq : 0 < q) (n : Site) :
    hasHalfFort b p q n = true ↔ HalfFort b n := by
  rw [hasHalfFort, List.any_eq_true]
  constructor
  · rintro ⟨v, _, h⟩
    have hpv := periodicLabels_axial p q v
    exact ((inspectOffers_spec per hpv hp hq n).mp h).halfFort hpv hp hq
  · intro fort
    obtain ⟨f, off⟩ := fort.offers (offerLimit p q n)
    obtain ⟨g, hg, go⟩ := off.periodic per
    obtain ⟨v, mem, eq⟩ := table_exists g (offerLimit p q n) (residuesBox p q)
    refine ⟨v, mem, (inspectOffers_spec per (periodicLabels_axial p q v) hp hq n).mpr ?_⟩
    have same : periodicLabels p q v = fun x => min (g x) (offerLimit p q n) := by
      funext x
      rw [periodicLabels, eq _ (repOf_mem hp hq x)]
      exact congrArg (fun z => min z _) (hg.reduce hp hq x)
    rw [same]
    exact go.cap

end Arena
