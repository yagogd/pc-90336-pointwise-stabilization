import Arena.Representatives
import Arena.Cold
import Arena.Words

namespace Arena

def ColdRepresentative (b : Field) (p q : Nat) : Prop :=
  ∃ v, Axial v p q ∧ Stabilizer b v ∧
    (ColdRow (residualTable b v) ∨ ColdCol (residualTable b v))

theorem ColdRepresentative.no_explosion {b : Field} {p q : Nat}
    (h : ColdRepresentative b p q) (per : Axial b p q) (hp : 0 < p) (hq : 0 < q) :
    ¬ Explosive b := by
  obtain ⟨v,pv,hv,cold⟩ := h
  have stable : Stable (residualTable b v) := by
    intro x; have := hv x; unfold residualTable; omega
  have pc := residual_axial per pv
  have no : ¬ Explosive (residualTable b v) := by
    rcases cold with hr|hc
    · exact hr.not_explosive stable pc hq
    · exact hc.not_explosive stable pc hp
  rintro ⟨m,hm,exp⟩
  have hn : ¬ Explodes (add (residualTable b v) O m) := fun he => no ⟨m,hm,he⟩
  obtain ⟨u,hu⟩ := no_explosion_iff.mp hn
  apply explodes_iff.mp exp
  refine ⟨fun x => u x + v x,?_⟩
  intro x
  have inc : incoming (fun z => u z + v z) x = incoming u x + incoming v x := by
    simp only [incoming]; omega
  have hs := hu x
  rw [inc]
  simp only [add,residualTable] at hs ⊢
  omega

theorem normalize_cold {b v : Field} {p q : Nat} (hv : Stabilizer b v)
    (per : Axial v p q) (hp : 0 < p) (hq : 0 < q) :
    ∃ w, Axial w p q ∧ Stabilizer b w ∧ residualTable b w = residualTable b v ∧
      ∀ x, w x ≤ toll (p+q) 0 := by
  obtain ⟨z,_,least⟩ := min_at (fun _ : Site => True) v O trivial
  have low (x : Site) : v z ≤ v x := least x trivial
  let w : Field := fun x => v x - v z
  have pw : Axial w p q := fun x i j => congrArg (fun t => t - v z) (per x i j)
  have pay (x : Site) : incoming w x + 4*v z = incoming v x := by
    have := low (E x)
    have := low (W x)
    have := low (N x)
    have := low (S x)
    simp only [w,incoming]; omega
  have coord (x : Site) : w x + v z = v x := Nat.sub_add_cancel (low x)
  have stable : Stabilizer b w := by
    intro x; have := hv x; have := pay x; have := coord x; omega
  refine ⟨w,pw,stable,?_,?_⟩
  · funext x; have := pay x; have := coord x; unfold residualTable; omega
  intro x
  obtain ⟨r,d,small,pd,ex⟩ := pw.representative hp hq (offset z x)
  have van : w (shift r x) = 0 := by
    rw [← pd, shift_assoc, shift_comm x d, ← shift_assoc, ← ex]
    simp [offset,shift,w]
  have base : Stabilizer (fun _ => 0) w := stab_mono (fun _ => Nat.zero_le _) stable
  have moved := stab_translate base (z:=x) (fun _ => rfl)
  have := to_origin moved r (p+q) 0 small (Nat.le_of_eq van)
  simpa only [O_shift] using this

def coldCheck (b v : Field) (p q : Nat) : Bool :=
  ((residuesBox p q).all fun x => decide (b x + incoming v x ≤ 4*v x+3)) &&
    (hasColdRow (residualTable b v) p q || hasColdRow (reflect (residualTable b v)) q p)

theorem coldCheck_spec {b v : Field} {p q : Nat} (per : Axial b p q) (pv : Axial v p q)
    (hp : 0 < p) (hq : 0 < q) :
    coldCheck b v p q = true ↔ Stabilizer b v ∧
      (ColdRow (residualTable b v) ∨ ColdCol (residualTable b v)) := by
  have pc := residual_axial per pv
  rw [coldCheck,Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true,
    hasColdRow_iff pc hp hq,hasColdRow_iff pc.reflect hq hp]
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨test,h⟩
    refine ⟨?_,h⟩
    intro x
    have h0 := test _ (repOf_mem hp hq x)
    simp only [repOf,pv.reduce hp hq x,per.reduce hp hq x,pv.incomes.reduce hp hq x] at h0
    exact h0
  · exact fun h => ⟨fun x _ => h.1 x,h.2⟩

def coldTest (a : Input) : Bool :=
  let p := width a
  let q := height a
  (labelTables (toll (p+q) 0) (residuesBox p q)).any fun f =>
    coldCheck (background a) (periodicLabels p q f) p q

theorem coldTest_spec (a : Input) :
    coldTest a = true ↔ ColdRepresentative (background a) (width a) (height a) := by
  let p := width a
  let q := height a
  have hp : 0 < p := Nat.succ_pos _
  have hq : 0 < q := Nat.succ_pos _
  have per := background_axial a
  unfold coldTest
  simp only [List.any_eq_true]
  constructor
  · rintro ⟨f,_,h⟩
    have hv := periodicLabels_axial p q f
    exact ⟨_,hv,(coldCheck_spec per hv hp hq).mp h⟩
  · rintro ⟨v,pv,hv,c⟩
    obtain ⟨w,pw,hw,eq,le⟩ := normalize_cold hv pv hp hq
    obtain ⟨f,mem,val⟩ := table_exists w (toll (p+q) 0) (residuesBox p q)
    have fw : periodicLabels p q f = w := by
      funext x
      rw [periodicLabels,val _ (repOf_mem hp hq x),Nat.min_eq_left (le _)]
      exact pw.reduce hp hq x
    refine ⟨f,mem,?_⟩
    change coldCheck _ (periodicLabels p q f) p q = true
    rw [fw,coldCheck_spec per pw hp hq,eq]
    exact ⟨hw,c⟩

/-- A total three-valued test. It gives no default verdict in the remaining cases. -/
def screen (a : Input) : Option Bool :=
  match classifyHigh a with
  | some r => some r
  | none => if coldTest a then some false else if pointTest a then some true else none

theorem screen_correct {a : Input} {r : Bool} (hr : screen a = some r) :
    r = true ↔ WordExplosive (background a) := by
  rw [wordExplosive_iff]
  unfold screen at hr
  cases h : classifyHigh a with
  | some v =>
    rw [h] at hr
    cases hr
    exact (classifyHigh_sound h).symm
  | none =>
    rw [h] at hr
    simp only at hr
    split at hr
    · rename_i e
      have hn := ((coldTest_spec a).mp e).no_explosion (background_axial a)
        (Nat.succ_pos _) (Nat.succ_pos _)
      cases hr
      simp [hn]
    · split at hr
      · rename_i e
        cases hr
        simp [(pointTest_sound e).2]
      · contradiction

theorem screen_none_iff (a : Input) :
    screen a = none ↔ classifyHigh a = none ∧
      ¬ ColdRepresentative (background a) (width a) (height a) ∧
      ¬ FortRepresentative (background a) (width a) (height a) := by
  rw [← coldTest_spec,← pointTest_spec]
  unfold screen
  cases classifyHigh a <;> cases coldTest a <;> cases pointTest a <;> simp
end Arena
