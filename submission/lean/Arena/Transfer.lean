import Arena.Dynamics
namespace Arena

def Adj (x y : Site) : Prop := y = E x ∨ y = W x ∨ y = N x ∨ y = S x

theorem Adj.symm {x y : Site} (e : Adj x y) : Adj y x := by
  rcases e with rfl | rfl | rfl | rfl
  · exact Or.inr (Or.inl (by simp [E,W]))
  · exact Or.inl (by simp [W,E])
  · exact Or.inr (Or.inr (Or.inr (by simp [S,N])))
  · exact Or.inr (Or.inr (Or.inl (by simp [S,N])))

theorem Adj.le_incoming {x y : Site} (e : Adj x y) (u : Field) : u y ≤ incoming u x := by
  unfold incoming
  rcases e with rfl | rfl | rfl | rfl <;> omega

def radius (x : Site) : Nat := x.1.natAbs + x.2.natAbs
theorem closer {x : Site} (hne : x ≠ O) : ∃ y, Adj x y ∧ radius y + 1 = radius x := by
  by_cases a : x.1 > 0
  · exact ⟨W x, Or.inr (Or.inl rfl), by simp only [W,radius]; omega⟩
  by_cases c : x.1 < 0
  · exact ⟨E x, Or.inl rfl, by simp only [E,radius]; omega⟩
  by_cases d : x.2 > 0
  · exact ⟨S x, Or.inr (Or.inr (Or.inr rfl)), by simp only [S,radius]; omega⟩
  have neg : x.2 < 0 := by
    apply Classical.byContradiction
    intro hn
    exact hne (Prod.ext (by unfold O; simp; omega) (by unfold O; simp; omega))
  exact ⟨N x, Or.inr (Or.inr (Or.inl rfl)), by simp only [N,radius]; omega⟩

def toll : Nat → Nat → Nat
  | 0, m => m
  | n+1, m => 4 * toll n m + 3

theorem toll_mono (n m : Nat) : m ≤ toll n m := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [toll]; omega

theorem toll_step (n m : Nat) : toll n (4*m+3) = toll (n+1) m := by
  induction n with
  | zero => rfl
  | succ n ih => rw [toll,ih]; rfl

theorem to_origin {b v : Field} (hv : Stabilizer b v) (x : Site) (r m : Nat)
    (hr : radius x ≤ r) (hm : v x ≤ m) : v O ≤ toll r m := by
  induction r generalizing x m with
  | zero =>
    have hx : x = O := by
      unfold radius at hr
      apply Prod.ext <;> simp only [O] <;> omega
    subst x
    exact hm
  | succ r ih =>
    by_cases h : x = O
    · subst x
      exact Nat.le_trans hm (toll_mono _ _)
    obtain ⟨y,e,hy⟩ := closer h
    have hc := hv x
    have hg := e.le_incoming v
    rw [← toll_step]
    exact ih y (4*m+3) (by omega) (by omega)

/-- A finite input can force any prescribed finite box, with no bound on its size. -/
theorem positive_box (b : Field) (R : Nat) :
    ∃ m : Nat, 0 < m ∧ ∀ u : Field, Stabilizer (add b O m) u →
      ∀ x : Site, x.1.natAbs ≤ R → x.2.natAbs ≤ R → 0 < u x := by
  let m := 4 * toll (R+R) 0 + 4
  refine ⟨m, by unfold m; omega, ?_⟩
  intro u hu x hx hy
  have h0 := hu O
  simp only [add, ↓reduceIte] at h0
  by_cases h : 0 < u x
  · exact h
  have := to_origin hu x (R+R) 0 (by unfold radius; omega) (by omega)
  unfold m at h0
  omega
end Arena
