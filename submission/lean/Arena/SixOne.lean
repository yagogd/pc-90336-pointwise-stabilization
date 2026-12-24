import Arena.SixFront

/-! Exact odometer of the one-grain avalanche. The activated upper
half-plane already has infinite support, but no site fires twice. -/
namespace Arena.Six

theorem row_zero {u : Field} (h : Stabilizer (add base source 1) u) : Row u 0 := by
  let P (x : Site) := 0 < u (x.1,0)
  have seed : P source := by
    have low := h (1,0)
    simp [base,source,add] at low
    change 0 < u (1,0)
    omega
  have move (x : Site) (hx : P x) (j : Int) (side : x.1 = j+1 ∨ x.1 = j-1) :
      0 < u (j,0) := by
    have bound := h (j,0)
    simp [add,base,incoming,E,W,N,S] at bound
    change 0 < u (x.1,0) at hx
    rcases side with e|e <;> rw [e] at hx <;> omega
  have hop (x : Site) (hx : P x) : P (E x) ∧ P (W x) ∧ P (N x) ∧ P (S x) :=
    ⟨move x hx (x.1+1) (by omega),move x hx (x.1-1) (by omega),hx,hx⟩
  exact fun i => site_induction P seed hop (i,0)

theorem one_le {u : Field} (h : Stabilizer (add base source 1) u) (x : Site) :
    top x ≤ u x := by
  obtain ⟨i,j⟩ := x
  have ctl : Controlled u 1 := by
    rintro a y (⟨hy,_⟩|⟨_,bad⟩)
    · have b := h (a,y)
      rw [show front (a,y) = base (a,y) by simp [front,hy]]
      unfold add at b
      omega
    · contradiction
  have every (n : Nat) : Row u n := by
    induction n with
    | zero => exact row_zero h
    | succ n ih =>
      apply next_row _ 1 ctl (by omega)
      rw [show (↑(n+1):Int)-1 = n by omega]
      exact ih
  unfold top
  split
  · rename_i ok
    change 0 ≤ j ∨ j = -1 ∧ i % 2 = 0 at ok
    rcases ok with high | ⟨rfl,par⟩
    · have p := every j.toNat i
      rw [Int.toNat_of_nonneg high] at p
      exact p
    have p := row_zero h i
    have b := h (i,-1)
    simp [add,base,par,incoming,E,W,N,S] at b
    omega
  · exact Nat.zero_le _

theorem exact_one : Odometer (add base source 1) top := by
  obtain ⟨u,hu⟩ := odometer_of_not_explodes (no_explosion_iff.mpr ⟨_,single⟩)
  have eq : u = top := funext fun x => Nat.le_antisymm (hu.le single x) (one_le hu.1 x)
  exact eq ▸ hu

#print axioms exact_one
end Arena.Six
