import Std

/-! A finite list can pool witnesses for an arbitrary finite family
of existential tests. There is no need to compare or encode its elements
in the proof of correctness, and repeated elements are allowed. -/

namespace Arena.Finite

variable {α β : Type}

def coverTest (xs : List α) (test : α → β → Bool) (ws : List β) : Bool :=
  xs.all fun x => ws.any (test x)

theorem coverTest_spec (xs : List α) (test : α → β → Bool) (ws : List β) :
    coverTest xs test ws = true ↔ ∀ x ∈ xs, ∃ w ∈ ws, test x w = true := by
  simp only [coverTest,List.all_eq_true,List.any_eq_true]

theorem coverTest_sound {xs : List α} {test : α → β → Bool} {ws : List β}
    (h : coverTest xs test ws = true) : ∀ x ∈ xs, ∃ w, test x w = true := by
  intro x hx
  obtain ⟨w,_,ok⟩ := (coverTest_spec ..).mp h x hx
  exact ⟨w,ok⟩

theorem coverTest_complete {xs : List α} {test : α → β → Bool}
    (h : ∀ x ∈ xs, ∃ w, test x w = true) : ∃ ws, coverTest xs test ws = true := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    obtain ⟨w,hw⟩ := h x (.head _)
    obtain ⟨ws,ok⟩ := ih (fun y hy => h y (.tail _ hy))
    refine ⟨w::ws,(coverTest_spec ..).mpr ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl|e
    · exact ⟨w,.head _,hw⟩
    obtain ⟨v,hv,yes⟩ := (coverTest_spec ..).mp ok y e
    exact ⟨v,.tail _ hv,yes⟩

theorem coverTest_iff (xs : List α) (test : α → β → Bool) :
    (∀ x ∈ xs, ∃ w, test x w = true) ↔ ∃ ws, coverTest xs test ws = true :=
  ⟨coverTest_complete,fun ⟨_,h⟩ => coverTest_sound h⟩

theorem coverTest_iff_of {xs : List α} {test : α → β → Bool} {P : α → Prop}
    (h : ∀ x ∈ xs, P x ↔ ∃ w, test x w = true) :
    (∀ x ∈ xs, P x) ↔ ∃ ws, coverTest xs test ws = true := by
  rw [← coverTest_iff]
  exact ⟨fun g x hx => (h _ hx).mp (g _ hx),fun g x hx => (h _ hx).mpr (g _ hx)⟩

end Arena.Finite
