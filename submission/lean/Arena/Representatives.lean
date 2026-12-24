import Arena.FortRadius

namespace Arena

/-! ## Search over equivalent representatives with the specified periods -/

/-- The auxiliary potential is integer and nonnegative. Subtracting its
minimum preserves the represented table. -/
def Represents (b c v : Field) : Prop :=
  ∀ x, b x + incoming v x = c x + 4 * v x

def FortRepresentative (b : Field) (p q : Nat) : Prop :=
  ∃ (c v : Field), Axial v p q ∧ Represents b c v ∧ Stable c ∧
    ∃ s : List Site, Activates c s

theorem Axial.incomes {v : Field} {p q : Nat} (h : Axial v p q) :
    Axial (incoming v) p q := by
  intro x i j
  let d : Site := (i * (p : Int), j * (q : Int))
  change incoming v (shift x d) = incoming v x
  have eq : (fun y => v (shift y d)) = v := funext (fun y => h y i j)
  rw [← shift_inc, eq]

def residualTable (b v : Field) : Field := fun x => b x + incoming v x - 4 * v x

theorem residual_axial {b v : Field} {p q : Nat} (h : Axial b p q) (g : Axial v p q) :
    Axial (residualTable b v) p q := by
  intro x i j
  simp only [residualTable, h x i j, g.incomes x i j, g x i j]

theorem Represents.residual {b c v : Field} (h : Represents b c v) :
    residualTable b v = c := by
  funext x
  unfold residualTable
  have := h x
  omega

theorem Represents.normalized {b c v : Field} {p q : Nat}
    (h : Represents b c v) (stable : Stable c) (per : Axial v p q)
    (hp : 0 < p) (hq : 0 < q) :
    ∃ w : Field, Axial w p q ∧ Represents b c w ∧ ∀ x, w x ≤ toll (p+q) 0 := by
  obtain ⟨z, _, least⟩ := min_at (fun _ : Site => True) v O trivial
  have low (x : Site) : v z ≤ v x := least x trivial
  let w : Field := fun x => v x - v z
  have pw : Axial w p q := fun x i j => congrArg (fun t => t - v z) (per x i j)
  have eq : Represents b c w := by
    intro x
    have e := h x
    have := low x
    have := low (E x)
    have := low (W x)
    have := low (N x)
    have := low (S x)
    simp only [incoming, w] at e ⊢
    omega
  have base : Stabilizer (fun _ => 0) w := by
    intro x
    change 0 + incoming w x ≤ _
    have := eq x
    have := stable x
    omega
  refine ⟨w, pw, eq, ?_⟩
  intro x
  obtain ⟨r, d, small, pd, ex⟩ := pw.representative hp hq (offset z x)
  have decomp : offset z x = shift r d := ex
  have van : w (shift r x) = 0 := by
    rw [← pd, shift_assoc, shift_comm x d, ← shift_assoc, ← decomp]
    simp [offset, shift, w]
  have moved := stab_translate base (z := x) (fun _ => rfl)
  have := to_origin moved r (p+q) 0 small (Nat.le_of_eq van)
  simpa only [O_shift] using this

def goodRepresentative (b v : Field) (p q : Nat) : Bool :=
  ((residuesBox p q).all fun x =>
    decide (4 * v x ≤ b x + incoming v x ∧ b x + incoming v x ≤ 4 * v x + 3)) &&
    passesForts (residualTable b v) p q

theorem goodRepresentative_iff {b v : Field} {p q : Nat}
    (per : Axial b p q) (pv : Axial v p q) (hp : 0 < p) (hq : 0 < q) :
    goodRepresentative b v p q = true ↔
      ∃ c : Field, Represents b c v ∧ Stable c ∧ ∃ s : List Site, Activates c s := by
  rw [goodRepresentative, Bool.and_eq_true, List.all_eq_true,
    passesForts_iff_activates (residual_axial per pv) hp hq]
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨check, hit⟩
    have bounds (x : Site) :
        4 * v x ≤ b x + incoming v x ∧ b x + incoming v x ≤ 4 * v x + 3 := by
      have atRep := check _ (repOf_mem hp hq x)
      simp only [repOf, pv.reduce hp hq x, per.reduce hp hq x, pv.incomes.reduce hp hq x] at atRep
      exact atRep
    refine ⟨_, ?_, ?_, hit⟩
    · intro x
      have := bounds x
      unfold residualTable
      omega
    · intro x
      have := bounds x
      unfold residualTable
      omega
  · rintro ⟨c, eq, stable, hit⟩
    rw [eq.residual]
    refine ⟨?_, hit⟩
    intro x _
    have := eq x
    have := stable x
    omega

/-- The explicit enumeration is finite but intentionally very expensive.
Its purpose is totality of the geometric representative test. -/
def representativeTest (b : Field) (p q : Nat) : Bool :=
  (labelTables (toll (p+q) 0) (residuesBox p q)).any fun f =>
    goodRepresentative b (periodicLabels p q f) p q

theorem representativeTest_iff {b : Field} {p q : Nat}
    (per : Axial b p q) (hp : 0 < p) (hq : 0 < q) :
    representativeTest b p q = true ↔ FortRepresentative b p q := by
  rw [representativeTest, List.any_eq_true]
  constructor
  · rintro ⟨f, _, good⟩
    have periodic := periodicLabels_axial p q f
    obtain ⟨c, h⟩ := (goodRepresentative_iff per periodic hp hq).mp good
    exact ⟨c, _, periodic, h⟩
  · rintro ⟨c, v, pv, eq, stable, hit⟩
    obtain ⟨w, pw, ew, low⟩ := eq.normalized stable pv hp hq
    obtain ⟨f, mem, val⟩ := table_exists w (toll (p+q) 0) (residuesBox p q)
    have equality : periodicLabels p q f = w := by
      funext x
      rw [periodicLabels, val _ (repOf_mem hp hq x), Nat.min_eq_left (low _)]
      exact pw.reduce hp hq x
    refine ⟨f, mem, ?_⟩
    rw [equality]
    exact (goodRepresentative_iff per pw hp hq).mpr ⟨c, ew, stable, hit⟩

theorem FortRepresentative.bound {b : Field} {p q : Nat}
    (fort : FortRepresentative b p q) (per : Axial b p q) (hp : 0 < p) (hq : 0 < q) :
    OscillationBound b (fortBound p q + toll (p+q) 0) := by
  obtain ⟨c, v, pv, eq, stable, hit⟩ := fort
  obtain ⟨w, pw, ew, low⟩ := eq.normalized stable pv hp hq
  have pc := residual_axial per pw
  rw [ew.residual] at pc
  have pass := (passesForts_iff_activates pc hp hq).mpr hit
  exact (passesForts_bound pc hp hq pass).transport low ew

def pointTest (a : Input) : Bool := representativeTest (background a) (width a) (height a)

theorem pointTest_spec (a : Input) :
    pointTest a = true ↔ FortRepresentative (background a) (width a) (height a) :=
  representativeTest_iff (background_axial a) (Nat.succ_pos _) (Nat.succ_pos _)

theorem pointTest_sound {a : Input} (h : pointTest a = true) :
    OscillationBound (background a)
      (fortBound (width a) (height a) + toll (width a+height a) 0) ∧ Explosive (background a) := by
  have bound := ((pointTest_spec a).mp h).bound (background_axial a)
    (Nat.succ_pos _) (Nat.succ_pos _)
  exact ⟨bound, bound.explosive⟩

/-! ## A necessary condition for a common oscillation bound -/

theorem oscillation_iff_bounded {b : Field} {D : Nat} (hb : Stable b) :
    OscillationBound b D ↔ ∀ v, Stabilizer b v → (∃ M, ∀ x, v x ≤ M) →
      ∀ x y, v x ≤ v y + D := by
  constructor
  · exact fun h v hv _ => h v hv
  · intro test v hv x y
    have h := test _ (stab_truncate hv (v x) (fun z _ => hb z))
      ⟨v x, fun z => Nat.min_le_right _ _⟩ x y
    simp only [Nat.min_self] at h
    omega

def FullFront (b : Field) (n : Site) : Prop :=
  ∃ (F : Region) (lo hi : Int), Fort b F ∧
    (∀ x, F x = true → lo ≤ projection n x) ∧ (∀ x, hi ≤ projection n x → F x = true)

private theorem period_below {b : Field} {n z : Site} (step : Period b z)
    (negative : projection n z < 0) (t : Int) :
    ∃ d, Period b d ∧ projection n d < t := by
  have many (k : Nat) : ∃ d, Period b d ∧ projection n d ≤ -(k : Int) := by
    induction k with
    | zero => exact ⟨O, period_zero b, by simp [O, projection]⟩
    | succ k ih =>
      obtain ⟨d, hd, low⟩ := ih
      exact ⟨_, hd.plus step, by rw [projection_shift]; omega⟩
  obtain ⟨d, hd, low⟩ := many (1-t).toNat
  exact ⟨d, hd, by omega⟩

theorem FullFront.unbounded {b : Field} {p q : Nat} {n : Site}
    (front : FullFront b n) (hb : Stable b) (per : Axial b p q)
    (hp : 0 < p) (hq : 0 < q) (ne : n ≠ O) (D : Nat) : ¬ OscillationBound b D := by
  obtain ⟨F, lo, hi, fort, floor, full⟩ := front
  obtain ⟨z, step, neg⟩ := negativePeriod per hp hq ne
  have layers (k : Nat) : ∃ (v : Field) (l h : Int), Stabilizer b v ∧
      (∀ x, v x ≤ k) ∧ (∀ x, projection n x ≤ l → v x = k) ∧
      (∀ x, h ≤ projection n x → v x = 0) := by
    induction k with
    | zero => exact ⟨fun _ => 0, 0, 0, stable_zero hb, by simp, by simp, by simp⟩
    | succ k ih =>
      obtain ⟨v, l, h, stable, bound, start, finish⟩ := ih
      obtain ⟨d, hd, low⟩ := period_below step neg (l-hi-radius n)
      let u : Field := fun x => v (shift x d)
      have hu : Stabilizer b u := stab_translate stable hd
      have high (x : Site) : u x ≤ k := bound _
      have wall (x : Site) (hx : projection n x ≤ hi + radius n) : u x = k :=
        start _ (by rw [projection_shift]; omega)
      let w : Field := fun x => u x + outside F x
      refine ⟨w, min (lo-1) hi, max hi (h-projection n d), ?_, ?_, ?_, ?_⟩
      · intro x
        have sum : incoming w x = incoming u x + incoming (outside F) x := by
          simp only [w, incoming]
          omega
        rw [sum]
        change b x + _ ≤ 4 * (u x + outside F x) + 3
        by_cases inside : F x = true
        · by_cases near : projection n x ≤ hi + radius n
          · have upper := incoming_mono (v := fun _ => k) high x
            have val := wall x near
            have quota := fort.2 x inside
            simp only [incoming] at upper quota ⊢
            omega
          · have zero (y : Site) (adj : Adj x y) : outside F y = 0 := by
              have := projection_step n adj.symm
              simp [outside, full y (by omega)]
            have empty : incoming (outside F) x = 0 := by
              rw [incoming, zero _ (.inl rfl), zero _ (.inr (.inl rfl)),
                zero _ (.inr (.inr (.inl rfl))), zero _ (.inr (.inr (.inr rfl)))]
            have := hu x
            omega
        · have own : outside F x = 1 := by simp [outside, inside]
          have val := wall x (by have := mt (full x) inside; omega)
          have upper := incoming_mono (v := fun _ => k) high x
          have mask := incoming_mono (u := outside F) (v := fun _ => 1)
            (fun y => by simp only [outside]; split <;> omega) x
          have := hb x
          simp only [incoming] at upper mask ⊢
          omega
      · intro x
        have := high x
        simp only [w, outside]
        split <;> omega
      · intro x hx
        have notIn : ¬ F x = true := fun e => by have := floor x e; omega
        simp [w, outside, notIn, wall x (by omega)]
      · intro x hx
        have zero := finish (shift x d) (by rw [projection_shift]; omega)
        simp [w, u, zero, outside, full x (by omega)]
  obtain ⟨v, l, h, hv, _, left, right⟩ := layers (D+1)
  obtain ⟨x, _, low⟩ := period_below step neg l
  obtain ⟨y, _, upper⟩ := period_below step neg (-h)
  have top := left x (Int.le_of_lt low)
  have bottom := right (offset O y) (by
    simp only [offset, O, projection, Int.mul_sub, Int.mul_zero] at upper ⊢
    omega)
  intro bound
  have := bound v hv x (offset O y)
  omega

end Arena
