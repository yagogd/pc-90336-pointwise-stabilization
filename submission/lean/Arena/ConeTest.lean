import Arena.Pins
namespace Arena

def testPeriod (a : Input) (z : Site) : Bool :=
  (List.range (width a)).all fun i =>
    (List.range (height a)).all fun j =>
      decide (background a (shift (i,j) z) = background a (i,j))

theorem testPeriod_spec (a : Input) (z : Site) :
    testPeriod a z = true ↔ Period (background a) z := by
  simp only [testPeriod,List.all_eq_true,List.mem_range,decide_eq_true_eq]
  constructor
  · intro test x
    let r : Site := (residue x.1 (width a),residue x.2 (height a))
    let l : Site := ((x.1 / width a) * width a, (x.2 / height a) * height a)
    have hper : Period (background a) l := (background_axial a).period _ _
    have eq : x = shift r l := by
      simp only [r,l,shift,residue_expand _ (show 0 < width a from Nat.succ_pos _),
        residue_expand _ (show 0 < height a from Nat.succ_pos _)]
    rw [eq,shift_assoc,shift_comm l z,← shift_assoc,hper,hper]
    exact test _ (residue_lt _ (Nat.succ_pos _)) _ (residue_lt _ (Nat.succ_pos _))
  · exact fun hz i _ j _ => hz (i,j)

/-- Cone obstacle restricted to the *actual* period group, not just the input basis. -/
def cone (a : Input) (T m : Nat) : Field := fun z =>
  if testPeriod a z then m - T * radius z else 0

theorem cone_le (a : Input) (T m : Nat) (x : Site) : cone a T m x ≤ m := by
  unfold cone; split <;> omega

theorem cone_support {a : Input} {T m : Nat} (h : 0 < T) (x : Site)
    (hx : m ≤ radius x) : cone a T m x = 0 := by
  have hm := Nat.mul_le_mul_right (radius x) (show 1 ≤ T from h)
  rw [Nat.one_mul] at hm
  unfold cone; split <;> omega

def axialSites (k : Nat) : List Site :=
  [(k,0),(-(k:Int),0),(0,k),(0,-(k:Int))]

theorem axial_mem (y : Site) (k : Nat) : y ∈ axialSites k ↔ Axis k y := by
  simp only [axialSites,List.mem_cons,List.not_mem_nil,or_false,Axis]

/-- Every call is a terminating structural recursion in time on the infinite plane. -/
def coneTrial (a : Input) (T k m t : Nat) : Bool :=
  (axialSites k).all fun y =>
    decide (m < relax (background a) (cone a T m) t y + T*k)

theorem coneTrial_spec (a : Input) (T k m t : Nat) :
    coneTrial a T k m t = true ↔
      ∀ y, Axis k y → m < relax (background a) (cone a T m) t y + T*k := by
  simp only [coneTrial,List.all_eq_true,axial_mem,decide_eq_true_eq]

theorem coneTrial_mono {a : Input} {T k m t s : Nat} (h : coneTrial a T k m t = true)
    (l : t ≤ s) : coneTrial a T k m s = true := by
  apply (coneTrial_spec ..).mpr
  intro y ey
  have := (coneTrial_spec ..).mp h y ey
  have := relax_mono (background a) (cone a T m) l y
  omega

private theorem synchronize (b g u : Field) (h : ∀ x, ∃ t, u x = relax b g t x)
    (xs : List Site) : ∃ t, ∀ x ∈ xs, u x ≤ relax b g t x := by
  induction xs with
  | nil => exact ⟨0,fun _ e => by simp at e⟩
  | cons x xs ih =>
    obtain ⟨t,ht⟩ := h x
    obtain ⟨s,hs⟩ := ih
    refine ⟨max t s,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl|e
    · rw [ht]
      exact relax_mono b g (Nat.le_max_left _ _) _
    · exact Nat.le_trans (hs y e) (relax_mono b g (Nat.le_max_right _ _) _)

theorem gap_iff_trials (a : Input) (T k : Nat) :
    AxisGap (background a) T k ↔ ∀ m, ∃ t, coneTrial a T k m t = true := by
  constructor
  · intro gap m
    obtain ⟨u,hu,att,bu⟩ := obstacle_bounded (background_stable a) (cone_le a T m)
    obtain ⟨w,env⟩ := exists_envelope (background a) u T
    have low : m ≤ w O := by
      obtain ⟨z,hz,he⟩ := env.1 O
      have hh := hu.1.2 z
      rw [cone,ite_eq_left ((testPeriod_spec a z).mpr hz)] at hh
      rw [O_shift] at he
      omega
    obtain ⟨t,ht⟩ := synchronize _ _ _ att (axialSites k)
    refine ⟨t,(coneTrial_spec ..).mpr ?_⟩
    intro y ey
    have e := gap w (env.stabilizes hu.1.1) ⟨m,env.bounded bu⟩ env.regular y ey
    have hh := ht y ((axial_mem ..).mpr ey)
    have hw := env.le y
    omega
  · intro trials w hw _ reg y ey
    obtain ⟨t,ht⟩ := trials (w O)
    have hmaj : Majorant (background a) (cone a T (w O)) w := by
      refine ⟨hw,?_⟩
      intro z
      unfold cone
      split
      · rename_i hz
        have h := reg O z ((testPeriod_spec a z).mp hz)
        rw [O_shift] at h
        omega
      · omega
    have he := (coneTrial_spec ..).mp ht y ey
    have hu := relax_le hmaj t y
    omega

/-- No parameters here are user-supplied bounds. The alternating quantifiers
remain mathematical obligations, not an instruction to stop at a plateau. -/
theorem cone_criterion (a : Input) :
    Explosive (background a) ↔
      ∃ T n : Nat, ∀ m : Nat, ∃ t : Nat,
        coneTrial a T (squarePeriod (width a) (height a) n) m t = true := by
  rw [four_axes (Nat.succ_pos _) (Nat.succ_pos _) (background_axial a) (background_stable a)]
  simp only [gap_iff_trials]
  rfl

/-- Ineffective rejection side, useful for falsifying quantifier swaps. -/
theorem failed_scales (a : Input) :
    ¬ Explosive (background a) ↔
      ∀ T n : Nat, ∃ m : Nat, ∀ t : Nat,
        coneTrial a T (squarePeriod (width a) (height a) n) m t = false := by
  rw [cone_criterion]
  constructor
  · intro h T n
    apply Classical.byContradiction
    intro he
    apply h
    refine ⟨T,n,fun m => ?_⟩
    apply Classical.byContradiction
    intro ht
    apply he
    refine ⟨m,fun t => ?_⟩
    cases e : coneTrial a T (squarePeriod (width a) (height a) n) m t with
    | false => rfl
    | true => exact False.elim (ht ⟨t,e⟩)
  · rintro h ⟨T,n,ht⟩
    obtain ⟨m,hm⟩ := h T n
    obtain ⟨t,e⟩ := ht m
    rw [hm t] at e
    contradiction
end Arena
