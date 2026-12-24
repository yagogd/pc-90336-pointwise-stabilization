import Arena.FinitePC

/-! Executable simultaneous search. A proof of termination is used by
Nat.find and erased by the compiler. At no point do we have to inspect
the proof or extract a witness from an existential proposition. -/
namespace Arena.Runtime
open Encodable

variable {α β : Type} [Encodable α] [Encodable β]

def sampleCode (f : α → Bool) (n : Nat) : Bool :=
  match decode (α:=α) n with
  | none => false
  | some a => f a

theorem sampleCode_iff {f : α → Bool} :
    (∃ n, sampleCode f n = true) ↔ ∃ a, f a = true := by
  constructor
  · rintro ⟨n,h⟩
    unfold sampleCode at h
    cases e : decode (α:=α) n with
    | none => simp [e] at h
    | some a => exact ⟨a,by simpa [e] using h⟩
  · rintro ⟨a,h⟩
    exact ⟨encode a,by simp [sampleCode,h]⟩

theorem halts {y : α → Bool} {n : β → Bool} {P : Prop}
    (hy : P ↔ ∃ a, y a = true) (hn : ¬ P ↔ ∃ b, n b = true) :
    ∃ k, (sampleCode y k || sampleCode n k) = true := by
  by_cases h : P
  · obtain ⟨k,e⟩ := sampleCode_iff.mpr (hy.mp h)
    exact ⟨k,by rw [e]; rfl⟩
  · obtain ⟨k,e⟩ := sampleCode_iff.mpr (hn.mp h)
    exact ⟨k,by simp [e]⟩

def race {P : Prop} (y : α → Bool) (n : β → Bool)
    (hy : P ↔ ∃ a, y a = true) (hn : ¬ P ↔ ∃ b, n b = true) : Bool :=
  sampleCode y (Nat.find (halts hy hn))

theorem race_iff {P : Prop} {y : α → Bool} {n : β → Bool}
    (hy : P ↔ ∃ a, y a = true) (hn : ¬ P ↔ ∃ b, n b = true) :
    race y n hy hn = true ↔ P := by
  constructor
  · intro h
    exact hy.mpr (sampleCode_iff.mp ⟨_,h⟩)
  · intro h
    exact (Bool.or_eq_true _ _ |>.mp (Nat.find_spec (halts hy hn))).resolve_right
      (fun e => hn.mpr (sampleCode_iff.mp ⟨_,e⟩) h)

#print axioms race_iff
end Arena.Runtime
