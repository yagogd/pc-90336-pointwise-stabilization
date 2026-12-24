import Arena.AltAtlasSide

/-! A least obstacle solver repeats on a strip tail as soon as two
sections (including both collars) agree. Compare the two cuts in opposite
directions. No bound on the first repeated section is required. -/
namespace Arena.Alt
open Arena.Point Arena.Slope

variable {b u v g : Field} {d x n X : Site} {W : Nat} {T : Int} {U : Site → Prop}

theorem stab_local (h : Stabilizer b u) (eq : v x = u x)
    (low : ∀ y, Adj x y → v y ≤ u y) : b x + incoming v x ≤ 4*v x + 3 := by
  rw [eq]
  exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (low (E x) (.inl rfl)) (low (W x) (.inr (.inl rfl))))
      (low (N x) (.inr (.inr (.inl rfl))))) (low (S x) (.inr (.inr (.inr rfl))))) _) (h x)

theorem cut_least (least : LeastMajorant b g u) (hv : Stabilizer b v)
    (clear : ∀ x, U x → g x = 0)
    (edge : ∀ x y, Adj x y → U x → ¬U y → u x = v x ∧ u y = v y)
    (hx : U x) : u x ≤ v x := by
  classical
  let w (x : Site) := if U x then v x else u x
  have hw : Stabilizer b w := by
    intro z
    by_cases hz : U z
    · apply stab_local hv (by simp [w,hz])
      intro y a
      by_cases hy : U y
      · simp [w,hy]
      · simp [w,hy,(edge z y a hz hy).2]
    · apply stab_local least.1.1 (by simp [w,hz])
      intro y a
      by_cases hy : U y
      · simp [w,hy,(edge y z a.symm hy hz).1]
      · simp [w,hy]
  have low (z : Site) : g z ≤ w z := by
    by_cases hz : U z
    · simp [clear z hz]
    · simpa only [w,ite_eq_right hz] using least.1.2 z
  simpa only [w,ite_eq_left hx] using least.2 w ⟨hw,low⟩ x

theorem equal_by_cut (least : LeastMajorant b g u) (pd : Period b d)
    (clear : ∀ x, U x → g x = 0 ∧ g (shift x d) = 0)
    (edge : ∀ x y, Adj x y → U x → ¬U y →
      u x = u (shift x d) ∧ u y = u (shift y d)) (hx : U x) :
    u x = u (shift x d) := by
  have back (z : Site) : shift (shift z (neg d)) d = z := by apply Prod.ext <;> simp only [shift,neg] <;> omega
  have back' (z : Site) : shift (shift z d) (neg d) = z := by apply Prod.ext <;> simp only [shift,neg] <;> omega
  apply Nat.le_antisymm (cut_least least (stab_translate least.1.1 pd)
    (fun z hz => (clear z hz).1) edge hx)
  have pd' : Period b (neg d) := pd.minus
  have le : u (shift x d) ≤ u (shift (shift x d) (neg d)) := by
    apply cut_least (U := fun z => U (shift z (neg d))) least (stab_translate least.1.1 pd')
    · intro z hz
      have := (clear _ hz).2
      rwa [back] at this
    · intro z y a hz hy
      obtain ⟨c,l⟩ := edge _ _ (adj_shift a (neg d)) hz hy
      rw [back] at c l
      exact ⟨c.symm,l.symm⟩
    · rwa [back']
  rwa [back'] at le

def Tip (n X : Site) (W : Nat) (T : Int) (x : Site) : Prop :=
  (projection n x).natAbs ≤ W ∧ T ≤ projection X x

theorem tip_cut (least : LeastMajorant b g u) (pd : Period b d)
    (forward : 0 ≤ projection X d)
    (clear : ∀ x, T ≤ projection X x → g x = 0)
    (seam : ∀ x, (projection n x).natAbs ≤ W + radius n →
      (projection X x-T).natAbs ≤ radius X → u x = u (shift x d))
    (side : ∀ x, T-radius X ≤ projection X x → Collar n W x → u x = u (shift x d))
    (hx : Tip n X W T x) : u x = u (shift x d) := by
  apply equal_by_cut (U := Tip n X W T) least pd _ _ hx
  · intro z h
    exact ⟨clear _ h.2,clear _ (by have := h.2; rw [projection_shift]; omega)⟩
  · intro z y a hz hy
    have := projection_step X a
    have := projection_step X a.symm
    have := projection_step n a
    have := projection_step n a.symm
    unfold Tip at *
    by_cases small : projection X y < T
    · exact ⟨seam z (by omega) (by omega),seam y (by omega) (by omega)⟩
    · exact ⟨side z (by omega) (by unfold Collar; omega),
        side y (by omega) (by unfold Collar; omega)⟩

end Arena.Alt
