import Arena
open Arena Arena.Adversarial
-- Physical input is a pair of predecessor periods and a list of columns.
#eval classifyHigh (0,0,[[2]])
#eval classifyHigh (0,0,[[3]])
#eval classifyHigh checker
#eval classifyHigh holes
#eval Torus.reduce (0,0,[[4]])
#eval Torus.reduce (0,0,[[3]])
#eval Torus.reduce (1,1,[[4,0],[0,0]])
#eval Torus.reduce (0,1,[[4,0]])
#eval Single.run (checker,0,0,0,1,2)
#eval Single.run (checker,0,2,0,2,0)
#eval count (add (background (0,0,[[3]])) O 1) 3 O
#eval count (add (background (0,0,[[2]])) O 1) 3 O
example : Torus.reduce (0,0,[[4]]) = none := by decide
example : Torus.reduce (0,1,[[4,0]]) = some (0,1,[[2,2]]) := by decide
example : Torus.reduce (1,1,[[4,0],[0,0]]) = some (1,1,[[0,2],[2,0]]) := by decide
set_option maxHeartbeats 3500000 in
theorem holesCertificate : certifiedSquare holes 2 5 = true := by decide
theorem holesActivated : Activates (background holes) (fortSquare 2) :=
  testSquare_activates (background_axial holes) (Nat.succ_pos _) (Nat.succ_pos _) holesCertificate
theorem residualFortPair :
    (classifyHigh holes = none ∧ classifyHigh checker = none) ∧
    (fortTest holes = true ∧ pointTest holes = true) ∧
    (fortTest checker = false ∧ pointTest checker = false) := by
  refine ⟨⟨holes_none,checker_none⟩,⟨(fortTest_spec _).mpr ⟨_, holesActivated⟩,?_⟩,?_,?_⟩
  · apply (pointTest_spec _).mpr
    exact ⟨background holes, fun _ => 0, fun _ _ _ => rfl, by intro x; simp [incoming],
      background_stable holes, _, holesActivated⟩
  · cases h : fortTest checker with
    | false => rfl
    | true => exact False.elim (checker_no (fortTest_sound h).2)
  · cases h : pointTest checker with
    | false => rfl
    | true => exact False.elim (checker_no (pointTest_sound h).2)
#print axioms holesCertificate
#print axioms residualFortPair
