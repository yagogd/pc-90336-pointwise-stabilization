import Arena.FinitePC

/-! The screened part of PC is decidable on arbitrary nonnegative inputs.
The unscreened stable cases retain both the physical list and its exact
coordinates. No test on the first few waves replaces the PC question. -/

namespace Arena.Finite

private theorem hot (b : Field) {p q r : Nat} (per : Axial b p q) (hp : 0 < p)
    (lo : p ≤ r) (no : ¬ ColdRow b) : HotRows b r := by
  intro j
  have ex : ∃ i : Int, 3 ≤ b (i,j) := by
    apply Classical.byContradiction
    intro hn
    exact no ⟨j,fun i => Nat.le_of_not_gt (fun h => hn ⟨i,h⟩)⟩
  obtain ⟨i,hi⟩ := ex
  have eq := per (residue i p,j) (i / p) 0
  simp only [residue_expand i hp,Int.zero_mul,Int.add_zero] at eq
  have lt := residue_lt i hp
  exact ⟨residue i p,by omega,by rwa [← eq]⟩

private theorem mask_stable {b : Field} {F : Region} (st : Stable b) (hf : Fort b F) :
    Stabilizer b (outside F) := by
  intro x
  by_cases h : F x = true
  · have eq : outside F x = 0 := by simp [outside,h]
    rw [eq]
    exact hf.2 x h
  · have eq : outside F x = 1 := by simp [outside,h]
    have mask := incoming_mono (u := outside F) (v := fun _ => 1)
      (fun y => by unfold outside; split <;> omega) x
    have := st x
    change incoming (outside F) x ≤ 4 at mask
    omega

theorem classified_point {a : Input} (h : classifyHigh a = some true) :
    pointTest a = true := by
  have ex := (classifyHigh_sound h).mpr rfl
  have st := background_stable a
  have per := background_axial a
  have hp : 0 < width a := Nat.succ_pos _
  have hq : 0 < height a := Nat.succ_pos _
  have nr : ¬ ColdRow (background a) := fun c => c.not_explosive st per hq ex
  have nc : ¬ ColdCol (background a) := fun c => c.not_explosive st per hp ex
  have cov := (classifyHigh_coverage a).mp (by rw [h]; rfl)
  have high := cov.resolve_left (fun e => e.elim nr nc)
  let r := width a + height a
  have rows : HotRows (background a) r := hot _ per hp (Nat.le_add_right _ _) nr
  have cols : HotCols (background a) r := hot _ per.reflect hq (Nat.le_add_left _ _) nc
  have hits : HitsAll (background a) (fortSquare r) := by
    intro F hf
    apply Classical.byContradiction
    intro miss
    have pos (i : Int) (hi : i.natAbs ≤ r) : 0 < outside F (i,0) := by
      have off : ¬ F (i,0) = true :=
        fun e => miss ⟨_,(mem_fortSquare _ _).mpr ⟨hi,by simp⟩,e⟩
      simp [outside,off]
    obtain ⟨x,hx⟩ := hf.1
    have := hot_spread high rows cols (mask_stable st hf) pos x
    simp [outside,hx] at this
  refine (pointTest_spec _).mpr ⟨background a,fun _ => 0,fun _ _ _ => rfl,?_,st,
    fortSquare r,(activates_iff_hits _ _).mpr hits⟩
  intro x
  simp [incoming]

theorem screen_point_iff (a : Input) : screen a = some true ↔ pointTest a = true := by
  constructor
  · intro h
    unfold screen at h
    cases e : classifyHigh a with
    | none =>
      rw [e] at h
      cases hc : coldTest a <;> cases hp : pointTest a <;> simp [hc,hp] at h ⊢
    | some r =>
      rw [e] at h
      cases h
      exact classified_point e
  · intro pass
    cases h : screen a with
    | none =>
      have fail := (screen_none_iff a).mp h
      exact False.elim (fail.2.2 ((pointTest_spec a).mp pass))
    | some r =>
      have eq := (screen_correct h).mpr ((wordExplosive_iff _).mpr (pointTest_sound pass).2)
      rw [eq]

end Arena.Finite

namespace Arena.Torus

/-- After screening, a certified nonexplosive background stabilizes every
list. A certified explosive background uses the point-class decision. -/
theorem screened_decision :
    ∃ d : Query → Bool, Computable d ∧ ∀ z, screen z.1 ≠ none →
      (d z = true ↔ ¬ InfiniteAt (deposit (background z.1) z.2) O) := by
  obtain ⟨f,hf,cf⟩ := Finite.pointPC
  refine ⟨fun z => bif pointTest z.1 then f z else true,
    Computable.cond (pointTest_primrec.comp Primrec.fst).to_comp hf (Computable.const true),?_⟩
  intro z hz
  dsimp only
  cases h : screen z.1 with
  | none => exact False.elim (hz h)
  | some r =>
    cases r with
    | true =>
      have e := (Finite.screen_point_iff _).mp h
      rw [e,Bool.cond_true]
      exact cf z e
    | false =>
      have e : pointTest z.1 = false := by
        cases e : pointTest z.1 with
        | false => rfl
        | true =>
          have := (Finite.screen_point_iff _).mpr e
          rw [h] at this
          contradiction
      rw [e,Bool.cond_false]
      refine iff_of_true rfl ?_
      intro inf
      have ex := (explosive_iff_some_list _).mpr ⟨z.2,propagates inf⟩
      have := (screen_correct h).mpr ((wordExplosive_iff _).mpr ex)
      contradiction

/-- Both original questions can now be restricted to the same residual
class of stable rectangular backgrounds. In PC, a query also carries
the arbitrary physical list. -/
theorem pc_screen_residual_iff :
    PCProblem raw ↔ ∃ g : Query → Bool, Computable g ∧
      ∀ z, screen z.1 = none → (g z = true ↔ ¬ InfiniteAt (deposit (background z.1) z.2) O) := by
  rw [pc_equiv]
  constructor
  · rintro ⟨d,h,c⟩
    exact ⟨d,h,fun z _ => c z⟩
  · rintro ⟨g,hg,hc⟩
    obtain ⟨d,hd,correct⟩ := screened_decision
    refine ⟨fun z => bif (screen z.1).isSome then d z else g z,
      Computable.cond (Primrec.option_isSome.comp
        (screen_primrec.comp Primrec.fst)).to_comp hd hg,?_⟩
    intro z
    dsimp only
    cases h : screen z.1 with
    | none => exact hc z h
    | some r => exact correct z (by simp [h])

def screenedRaw (z : Query) : Bool :=
  !(atRest (terminal z.1)) || (screen (terminal z.1)).isSome

theorem screenedRaw_primrec : Primrec screenedRaw :=
  Primrec.or.comp (Primrec.not.comp (atRest_pr.comp (terminal_pr.comp Primrec.fst)))
    (Primrec.option_isSome.comp (screen_primrec.comp (terminal_pr.comp Primrec.fst)))

theorem screened_raw_decision :
    ∃ d : Query → Bool, Computable d ∧ ∀ z, screenedRaw z = true →
      (d z = true ↔ ¬ InfiniteAt (deposit (raw z.1) z.2) O) := by
  obtain ⟨f,hf,cf⟩ := screened_decision
  refine ⟨liftPC f,liftPC_computable hf,?_⟩
  intro z hz
  rw [pc_terminal]
  unfold liftPC
  cases h : atRest (terminal z.1) with
  | false => simp
  | true =>
    have pass : screen (terminal z.1) ≠ none := by
      intro e
      simp [screenedRaw,h,e] at hz
    simpa only [Bool.cond_true,true_and] using cf (terminal z.1,z.2) pass

end Arena.Torus
