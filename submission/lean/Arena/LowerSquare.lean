import Arena.LowerCertificate

/-! A finite square test with two axis reflections. Symmetry of an
unknown stabilizer is never required. -/
namespace Arena.LowerCertificate

abbrev Data := Nat → Nat → Nat

def away (i : Nat) := if i = 0 then 1 else i-1

theorem pair_reflect (f : Nat → Nat) (k : Int) :
    f (k+1).natAbs + f (k-1).natAbs =
    f (k.natAbs+1) + f (away k.natAbs) := by
  by_cases hk : k = 0
  · subst k
    rfl
  by_cases hp : 0 < k
  · rw [show (k+1).natAbs = k.natAbs + 1 by omega,
        show (k-1).natAbs = away k.natAbs by unfold away; split <;> omega]
  · rw [show (k-1).natAbs = k.natAbs + 1 by omega,
        show (k+1).natAbs = away k.natAbs by unfold away; split <;> omega,
        Nat.add_comm]

def amount (m i j : Nat) := if i+j = 0 then 2+m else 2

def cell (g : Data) (m i j : Nat) : Bool :=
  let c := credit (g i j)
  decide (hits (g i j) = 0 ∨
    4 * hits (g i j) + 4 ≤ amount m i j +
      (c (g (i+1) j) + c (g (away i) j) + c (g i (j+1)) + c (g i (away j))))

def plane (g : Data) : Field := fun x => g x.1.natAbs x.2.natAbs

theorem of_cell (g : Data) (m : Nat) (tests : ∀ i j, cell g m i j = true) :
    Certified (add (fun _ => 2) O m) (plane g) := by
  rintro ⟨x,y⟩
  have t := tests x.natAbs y.natAbs
  simp only [cell,decide_eq_true_eq] at t
  have eq : add (fun _ => 2) O m (x,y) = amount m x.natAbs y.natAbs := by
    simp only [add,amount,O,Prod.mk.injEq]
    split <;> split <;> omega
  have h := pair_reflect (fun a => credit (g x.natAbs y.natAbs) (g a y.natAbs)) x
  have k := pair_reflect (fun a => credit (g x.natAbs y.natAbs) (g x.natAbs a)) y
  simp only [eq,plane,E,W,N,S]
  rcases t with t | t
  · exact Or.inl t
  · exact Or.inr (by omega)

def below : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n+1, p => p n && below n p

theorem below_all {p : Nat → Bool} {n : Nat} (ok : below n p = true)
    (i : Nat) (hi : i < n) : p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    obtain ⟨pn,r⟩ := Bool.and_eq_true _ _ |>.mp ok
    by_cases h : i = n
    · exact h.symm ▸ pn
    exact ih r (by omega)

def square (g : Data) (r m : Nat) : Bool :=
  below (r+1) fun i =>
    decide (0 < hits (g i 0)) && below (r+1) (cell g m i)

theorem square_forces {g : Data} {r m : Nat}
    (outside : ∀ i j, r < i ∨ r < j → g i j = 0)
    (ok : square g r m = true) {u : Field}
    (stable : Stabilizer (add (fun _ => 2) O m) u) :
    ∀ x : Int, x.natAbs ≤ r → 0 < u (x,0) := by
  have valid (i j : Nat) : cell g m i j = true := by
    by_cases out : r < i ∨ r < j
    · simp only [cell,outside _ _ out,decide_eq_true_eq]
      exact Or.inl rfl
    have row := (Bool.and_eq_true _ _).mp (below_all ok i (by omega))
    exact below_all row.2 j (by omega)
  intro x hx
  have row := (Bool.and_eq_true _ _).mp (below_all ok x.natAbs (by omega))
  exact Nat.lt_of_lt_of_le (of_decide_eq_true row.1)
    (lower (of_cell g m valid) stable (x,0))

end Arena.LowerCertificate
