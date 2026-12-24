import Arena.RunPanelBasic

/-! Reject impossible dimensions before building any path formula. The
filter is justified for every coded panel and every proposed witness. -/
namespace Arena.Runtime.Panel

open Arena.Finite Arena.Point

def fitsBudget (p q : Nat) (xs : Table) (N : Nat) (e : Pinned.Panel)
    (w : PanelWitness) : Bool :=
  let M := w.1.1
  let L := w.1.2.1
  let R := w.1.2.2.1
  let cost := L + armBudget p q e.Y + armBudget p q e.X
  decide (determinant e.X e.Y ≠ 0) &&
    decide (M + radius e.X + radius e.Y + 1 ≤ L) &&
    (if e.wall then decide ((R:Int) + w.2.2.2.1.1 ≤ M ∧ cost ≤ N)
     else decide ((R:Int) ≤ M ∧ cost + radius e.Y + radius e.X + w.2.1.1 + w.2.1.2.1 ≤ N)) &&
    @decide _ (pins xs e.X e.Y M)

theorem fitsBudget_of_checks {b : Field} {p q : Nat} {xs : Table} {H : Signed}
    {N : Nat} {e : Pinned.Panel} {w : PanelWitness}
    (h : PanelVerify.checks b p q xs H N e w) : fitsBudget p q xs N e w = true := by
  obtain ⟨det,_,_,_,caps,_,wide,_,mode⟩ := h
  simp only [fitsBudget,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨⟨det,wide⟩,?_⟩,caps⟩
  unfold PanelVerify.branch at mode
  cases eq : e.wall
  · rw [eq,ite_eq_right (by decide : ¬ false = true)] at mode
    exact decide_eq_true mode.2.2.2.2
  · rw [ite_eq_left eq] at mode
    exact decide_eq_true mode.2.2.2.2.2.2.2

@[inline] def guarded {b : Field} {p q : Nat} {xs : Table} {H : Signed}
    {N : Nat} {e : Pinned.Panel} {w : PanelWitness}
    (next : Unit → Decidable (PanelVerify.checks b p q xs H N e w)) :
    Decidable (PanelVerify.checks b p q xs H N e w) :=
  if ok : fitsBudget p q xs N e w = true then next ()
  else .isFalse (fun h => ok (fitsBudget_of_checks h))

#print axioms fitsBudget_of_checks
end Arena.Runtime.Panel
