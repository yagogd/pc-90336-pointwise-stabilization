import Arena.Recursion

/-! Terminating searches. Existence of a witness is used only to prove
that a particular partial recursive search halts at every allowed input.
Inputs outside a computable guard receive an explicit default value. -/

namespace Arena.Finite
open Encodable

variable {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]

theorem firstHit {f : α → Nat → Option β} (hf : Computable₂ f)
    (htotal : ∀ a, ∃ n b, f a n = some b) :
    ∃ d : α → β, Computable d ∧ ∀ a, ∃ n, f a n = some (d a) := by
  have dom (a : α) : (Nat.rfindOpt (f a)).Dom := Nat.rfindOpt_dom.mpr (htotal a)
  let d := fun a => (Nat.rfindOpt (f a)).get (dom a)
  have hits (a : α) : d a ∈ Nat.rfindOpt (f a) := Part.get_mem (dom a)
  exact ⟨d,(Partrec.rfindOpt hf).of_eq_tot hits,fun a => Nat.rfindOpt_spec (hits a)⟩

theorem typedHitOn {guard : α → Bool} (hg : Computable guard) (fallback : γ)
    {f : α → β → Option γ} (hf : Computable₂ f)
    (htotal : ∀ a, guard a = true → ∃ w c, f a w = some c) :
    ∃ d : α → γ, Computable d ∧
      (∀ a, guard a = true → ∃ w, f a w = some (d a)) ∧
      (∀ a, guard a = false → d a = fallback) := by
  let g (a : α) (n : Nat) :=
    bif guard a then (decode (α:=β) n).bind (f a) else some fallback
  have cg : Computable₂ g := Computable.cond (hg.comp Computable.fst)
    (Computable.bind_decode_iff.mpr hf) (Computable.const (some fallback))
  have total (a : α) : ∃ n c, g a n = some c := by
    cases h : guard a with
    | false => exact ⟨0,fallback,by simp [g,h]⟩
    | true =>
      obtain ⟨w,c,hw⟩ := htotal a h
      exact ⟨encode w,c,by simp [g,h,hw]⟩
  obtain ⟨d,hd,hit⟩ := firstHit cg total
  refine ⟨d,hd,?_,?_⟩
  · intro a h
    obtain ⟨n,hn⟩ := hit a
    cases e : decode (α:=β) n with
    | none => simp [g,h,e] at hn
    | some w => exact ⟨w,by simpa only [g,h,Bool.cond_true,e,Option.bind_some] using hn⟩
  · intro a h
    obtain ⟨_,hn⟩ := hit a
    simpa [g,h] using hn.symm

theorem typedHit {f : α → β → Option γ} (hf : Computable₂ f)
    (htotal : ∀ a, ∃ w c, f a w = some c) :
    ∃ d : α → γ, Computable d ∧ ∀ a, ∃ w, f a w = some (d a) := by
  have total (a : α) : ∃ n c, (decode (α:=β) n).bind (f a) = some c := by
    obtain ⟨w,c,hw⟩ := htotal a
    exact ⟨encode w,c,by simp [hw]⟩
  obtain ⟨d,hd,hit⟩ := firstHit (Computable.bind_decode_iff.mpr hf) total
  refine ⟨d,hd,?_⟩
  intro a
  obtain ⟨n,hn⟩ := hit a
  cases e : decode (α:=β) n with
  | none => simp [e] at hn
  | some w => exact ⟨w,by simpa [e] using hn⟩

theorem witness {test : α → β → Bool} (hc : Computable₂ test)
    (hex : ∀ a, ∃ w, test a w = true) :
    ∃ d : α → β, Computable d ∧ ∀ a, test a (d a) = true := by
  let f (a : α) (w : β) := bif test a w then some w else none
  have hf : Computable₂ f :=
    Computable.cond hc (Computable.option_some.comp Computable.snd) (Computable.const none)
  have total (a : α) : ∃ w c, f a w = some c := by
    obtain ⟨w,hw⟩ := hex a
    exact ⟨w,w,by simp [f,hw]⟩
  obtain ⟨d,hd,hit⟩ := typedHit hf total
  refine ⟨d,hd,?_⟩
  intro a
  obtain ⟨w,hw⟩ := hit a
  cases h : test a w <;> simp [f,h] at hw
  exact hw ▸ h

/-- Two distinct types of certificates, with a single search over the
codes of their disjoint union. The result is a total function. -/
theorem decideByCertificatesOn {P : α → Prop} {guard : α → Bool} (hg : Computable guard)
    {yes : α → β → Bool} {no : α → γ → Bool}
    (hy : Computable₂ yes) (hn : Computable₂ no)
    (sy : ∀ a, guard a = true → (P a ↔ ∃ w, yes a w = true))
    (sn : ∀ a, guard a = true → (¬ P a ↔ ∃ w, no a w = true)) :
    ∃ d : α → Bool, Computable d ∧ ∀ a, guard a = true → (d a = true ↔ P a) := by
  let f (a : α) (w : β ⊕ γ) : Option Bool := Sum.casesOn w
    (fun y => bif yes a y then some true else none)
    (fun n => bif no a n then some false else none)
  have hf : Computable₂ f := by
    unfold Computable₂ f
    apply Computable.sumCasesOn Computable.snd
    · exact Computable.cond (hy.comp (Computable.fst.comp Computable.fst) Computable.snd)
        (Computable.const (some true)) (Computable.const none)
    · exact Computable.cond (hn.comp (Computable.fst.comp Computable.fst) Computable.snd)
        (Computable.const (some false)) (Computable.const none)
  have total (a : α) (h : guard a = true) : ∃ w c, f a w = some c := by
    by_cases hp : P a
    · obtain ⟨w,hw⟩ := (sy a h).mp hp
      exact ⟨.inl w,true,by simp [f,hw]⟩
    · obtain ⟨w,hw⟩ := (sn a h).mp hp
      exact ⟨.inr w,false,by simp [f,hw]⟩
  obtain ⟨d,hd,hit,_⟩ := typedHitOn hg false hf total
  refine ⟨d,hd,?_⟩
  intro a h
  obtain ⟨w,hw⟩ := hit a h
  cases w with
  | inl y =>
    cases e : yes a y <;> simp [f,e] at hw
    exact iff_of_true hw ((sy a h).mpr ⟨y,e⟩)
  | inr n =>
    cases e : no a n <;> simp [f,e] at hw
    exact iff_of_false (by simp [← hw]) ((sn a h).mpr ⟨n,e⟩)

theorem decideByCertificates {P : α → Prop}
    {yes : α → β → Bool} {no : α → γ → Bool}
    (hy : Computable₂ yes) (hn : Computable₂ no)
    (sy : ∀ a, P a ↔ ∃ w, yes a w = true)
    (sn : ∀ a, ¬ P a ↔ ∃ w, no a w = true) :
    ∃ d : α → Bool, Computable d ∧ ∀ a, d a = true ↔ P a := by
  obtain ⟨d,hd,h⟩ := decideByCertificatesOn (Computable.const true) hy hn
    (fun a _ => sy a) (fun a _ => sn a)
  exact ⟨d,hd,fun a => h a rfl⟩

end Arena.Finite
