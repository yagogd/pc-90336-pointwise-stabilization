import Arena.FinitePhaseEffective
import Arena.FinitePatch

/-! Canonical tables expose every signed profile to an arbitrary computable
predicate. Even if the generating list changes order or contains duplicates,
the predicate always sees the same representation of a given profile. -/

namespace Arena.Finite

open Slope

variable {α β : Type} [Primcodable α] [Primcodable β]

abbrev Profile := Table

def encodeProfile (p q : Nat) (v : Site) (f : Signed) : Profile :=
  tabulate (bias (profileBound p q v) f) (residuesBox p q)

def decodeProfile (p q : Nat) (v : Site) (t : Profile) : Signed :=
  fromLabels p q v (lookup t)

theorem decode_encode {b : Field} {p q : Nat} {v : Site} {f : Signed}
    (hp : 0 < p) (hq : 0 < q) (ha : Affine p q v f) (hg : Good b f) (hz : f O = 0) :
    decodeProfile p q v (encodeProfile p q v f) = f := by
  funext x
  have hx := repOf_mem hp hq x
  have bd := profile_bound hp hq ha hg hz hx
  have e := ha.expand hp hq x
  unfold decodeProfile fromLabels phase unbias encodeProfile
  rw [lookup_tabulate _ _ _ hx]
  unfold bias
  omega

def profileTest (a : Input) (v : Site) (test : Profile → Bool) : Bool :=
  phaseScan (background a) (width a) (height a) v
    (fun f => test (encodeProfile (width a) (height a) v f))

theorem profileTest_iff (a : Input) (v : Site) (test : Profile → Bool) :
    profileTest a v test = true ↔ ∃ f, Affine (width a) (height a) v f ∧
      Good (background a) f ∧ f O = 0 ∧ test (encodeProfile (width a) (height a) v f) = true :=
  phaseScan_iff (background_axial a) (Nat.succ_pos _) (Nat.succ_pos _) v _

theorem tabulate_pr {f : α → Field} {s : α → List Site} (hf : Primrec₂ f) (hs : Primrec s) :
    Primrec (fun z => tabulate (f z) (s z)) :=
  Primrec.list_map hs (Primrec.snd.pair hf)

theorem encodeProfile_pr {p q : α → Nat} {v : α → Site} {f : α → Signed}
    (hp : Primrec p) (hq : Primrec q) (hv : Primrec v) (hf : Primrec₂ f) :
    Primrec (fun z => encodeProfile (p z) (q z) (v z) (f z)) :=
  tabulate_pr (bias_pr (profileBound_pr hp hq hv) hf) (residuesBox_pr.comp hp hq)

theorem decodeProfile_pr {p q : α → Nat} {v : α → Site} {t : α → Profile}
    (hp : Primrec p) (hq : Primrec q) (hv : Primrec v) (ht : Primrec t) :
    Primrec₂ (fun z => decodeProfile (p z) (q z) (v z) (t z)) :=
  fromLabels_pr hp hq hv (pull lookup_pr ht)

theorem profileTest_pr {a : α → Input} {v : α → Site} {test : α → Profile → Bool}
    (ha : Primrec a) (hv : Primrec v) (ht : Primrec₂ test) :
    Primrec (fun z => profileTest (a z) (v z) (test z)) := by
  have hp := width_pr.comp ha
  have hq := height_pr.comp ha
  refine phaseScan_pr (test := fun z f =>
    test z (encodeProfile (width (a z)) (height (a z)) (v z) f))
    (pull background_pr ha) hp hq hv ?_
  intro γ _ s f hs hf
  exact ht.comp hs (encodeProfile_pr (hp.comp hs) (hq.comp hs) (hv.comp hs) hf)

private def visit (l : List β) (test : β → Bool) (d : β) (n : Nat) : Bool :=
  Nat.rec false (fun k prev => prev || test (l.getD k d)) n

omit [Primcodable β] in
private theorem visit_spec (l : List β) (test : β → Bool) (d : β) (n : Nat) :
    visit l test d n = true ↔ ∃ i < n, test (l.getD i d) = true := by
  induction n with
  | zero => simp [visit]
  | succ n ih =>
    change (visit l test d n || test (l.getD n d)) = true ↔ _
    rw [Bool.or_eq_true,ih]
    constructor
    · rintro (⟨i,hi,h⟩|h)
      · exact ⟨i,by omega,h⟩
      · exact ⟨n,by omega,h⟩
    · rintro ⟨i,hi,h⟩
      by_cases he : i = n
      · subst i; exact Or.inr h
      · exact Or.inl ⟨i,by omega,h⟩

theorem list_any_computable {l : α → List β} {test : α → β → Bool}
    (hl : Computable l) (ht : Computable₂ test) (d : β) :
    Computable (fun z => (l z).any (test z)) := by
  let step := fun (z : α) (s : Nat × Bool) => s.2 || test z ((l z).getD s.1 d)
  have st : Computable₂ step :=
    Primrec.or.to_comp.comp (Computable.snd.comp Computable.snd)
      (ht.comp Computable.fst ((Primrec.list_getD d).to_comp.comp
        (hl.comp Computable.fst) (Computable.fst.comp Computable.snd)))
  refine (Computable.nat_rec (Primrec.list_length.to_comp.comp hl)
    (Computable.const false) st).of_eq ?_
  intro z
  apply Bool.eq_iff_iff.mpr
  change visit (l z) (test z) d (l z).length = true ↔ _
  rw [visit_spec,List.any_eq_true]
  constructor
  · rintro ⟨i,h,e⟩
    simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,Option.getD_some] at e
    exact ⟨_,List.getElem_mem h,e⟩
  · rintro ⟨c,h,e⟩
    obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp h
    exact ⟨i,hi,by simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,eq,e]⟩

theorem anyLabel_computable {L : α → Nat} {xs : α → List Site} {test : α → Field → Bool}
    (hL : Computable L) (hxs : Computable xs)
    (ht : Computable₂ (fun a t => test a (lookup t))) :
    Computable (fun a => (labelTables (L a) (xs a)).any (test a)) := by
  refine (list_any_computable (tables_pr.to_comp.comp hL hxs) ht []).of_eq ?_
  intro a
  rw [← tables_exact,List.any_map]
  rfl

theorem phaseScan_computable {b : α → Field} {p q : α → Nat} {v : α → Site}
    {test : α → Signed → Bool} (hb : Primrec₂ b) (hp : Primrec p) (hq : Primrec q)
    (hv : Primrec v) (ht : Computable₂ (fun z t =>
      test z (decodeProfile (p z) (q z) (v z) t))) :
    Computable (fun z => phaseScan (b z) (p z) (q z) (v z) (test z)) := by
  have hf : Primrec₂ (fun z : α × Table =>
      decodeProfile (p z.1) (q z.1) (v z.1) z.2) :=
    decodeProfile_pr (hp.comp Primrec.fst) (hq.comp Primrec.fst) (hv.comp Primrec.fst) Primrec.snd
  have bd := Primrec.nat_mul.comp (Primrec.const 2) (profileBound_pr hp hq hv)
  unfold phaseScan
  apply anyLabel_computable bd.to_comp (residuesBox_pr.comp hp hq).to_comp
  exact Primrec.and.to_comp.comp (phaseCheck_pr (weaken hb)
    (hp.comp Primrec.fst) (hq.comp Primrec.fst) hf).to_comp ht

private theorem profile_test_aux {a : α → Input} {v : α → Site} {test : α → Profile → Bool}
    (ha : Primrec a) (hv : Primrec v) (ht : Computable₂ test) :
    Computable (fun z => profileTest (a z) (v z) (test z)) := by
  have hp := width_pr.comp ha
  have hq := height_pr.comp ha
  have fp : Primrec (fun z : α × Table => width (a z.1)) := hp.comp Primrec.fst
  have fq : Primrec (fun z : α × Table => height (a z.1)) := hq.comp Primrec.fst
  have fv : Primrec (fun z : α × Table => v z.1) := hv.comp Primrec.fst
  exact phaseScan_computable (test := fun z f =>
    test z (encodeProfile (width (a z)) (height (a z)) (v z) f))
    (pull background_pr ha) hp hq hv (ht.comp Computable.fst
      (encodeProfile_pr fp fq fv (decodeProfile_pr fp fq fv Primrec.snd)).to_comp)

private theorem parameters {a : α → Input} {v : α → Site} {test : α → Profile → Bool}
    (F : Input → Site → (Profile → Bool) → Bool) (ha : Computable a) (hv : Computable v)
    (ht : Computable₂ test) (h : ∀ {γ : Type} [Primcodable γ] {p : γ → Input}
      {w : γ → Site} {g : γ → Profile → Bool}, Primrec p → Primrec w → Computable₂ g →
        Computable (fun z => F (p z) (w z) (g z))) :
    Computable (fun z => F (a z) (v z) (test z)) := by
  have ha' : Primrec (fun z : α × Input × Site => z.2.1) := Primrec.fst.comp Primrec.snd
  have hv' : Primrec (fun z : α × Input × Site => z.2.2) := Primrec.snd.comp Primrec.snd
  have ht' : Computable₂ (fun z : α × Input × Site => test z.1) :=
    ht.comp (Computable.fst.comp Computable.fst) Computable.snd
  have args : Computable (fun z => (z,a z,v z)) := Computable.id.pair (ha.pair hv)
  exact (h ha' hv' ht').comp args

theorem profileTest_computable {a : α → Input} {v : α → Site} {test : α → Profile → Bool}
    (ha : Computable a) (hv : Computable v) (ht : Computable₂ test) :
    Computable (fun z => profileTest (a z) (v z) (test z)) :=
  parameters profileTest ha hv ht (fun hp hw hg => profile_test_aux hp hw hg)

end Arena.Finite
