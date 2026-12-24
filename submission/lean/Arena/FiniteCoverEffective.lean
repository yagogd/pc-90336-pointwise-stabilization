import Arena.FiniteCover
import Arena.Recursion

namespace Arena.Finite

variable {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]

theorem coverTest_pr {xs : γ → List α} {test : γ → α → β → Bool} {ws : γ → List β}
    (hx : Primrec xs) (ht : Primrec (fun z : (γ × α) × β => test z.1.1 z.1.2 z.2))
    (hw : Primrec ws) : Primrec (fun z => coverTest (xs z) (test z) (ws z)) := by
  unfold coverTest
  apply Primrec.list_all hx
  apply Primrec.list_any (hw.comp Primrec.fst)
  exact ht

end Arena.Finite
