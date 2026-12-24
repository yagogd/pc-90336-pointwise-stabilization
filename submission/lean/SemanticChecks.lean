import Arena
/- A regression against identifying an infinite toppled set with explosion. -/
namespace Arena.SemanticChecks

def stripe : Input := (0,1,[[3,0]])
def initial := add (background stripe) O 1
def line : Field := fun x => if x.2 = 0 then 1 else 0

theorem stripe_no : ¬ WordExplosive (background stripe) := by
  rw [wordExplosive_iff,classifyHigh_sound (a:=stripe) (r:=false) (by decide)]
  decide

theorem stripe_value (i j : Int) :
    background stripe (i,j) = if j % 2 = 0 then 3 else 0 := by
  have hx : residue i 1 = 0 := by simp [residue]
  change (([[3,0]].getD (residue i 1) []).getD (residue j 2) 0) % 4 = _
  rw [hx]
  by_cases h : j % 2 = 0
  · rw [ite_eq_left h, show residue j 2 = 0 by unfold residue; omega]
    decide
  · rw [ite_eq_right h, show residue j 2 = 1 by unfold residue; omega]
    decide

theorem line_upper : Stabilizer initial line := by
  rintro ⟨i,j⟩
  by_cases z : j = 0
  · subst j
    simp [initial,add,stripe_value,incoming,line,E,W,N,S,O]
    split <;> omega
  have ne : (i,j) ≠ O := fun e => z (congrArg Prod.snd e)
  by_cases a : j+1 = 0
  · rw [show j = -1 by omega]
    simp [initial,add,stripe_value,incoming,line,E,W,N,S,O]
  by_cases b : j-1 = 0
  · rw [show j = 1 by omega]
    simp [initial,add,stripe_value,incoming,line,E,W,N,S,O]
  simp [initial,add,ne,incoming,line,E,W,N,S,z,a,b]
  exact background_stable stripe _

theorem forward (n : Nat) :
    1 ≤ count initial (n+1) ((n:Int),0) := by
  induction n with
  | zero => decide
  | succ n ih =>
    let x : Site := ((↑(n+1):Int),0)
    have h : 3 ≤ initial x := by
      unfold initial add x
      rw [stripe_value,ite_eq_left (by decide)]
      omega
    have e : W x = ((n:Int),0) := by simp [x,W]
    have w : 1 ≤ count initial (n+1) (W x) := e.symm ▸ ih
    change 1 ≤ step initial (count initial (n+1)) x
    unfold step
    by_cases ok : enabled initial (count initial (n+1)) x
    · rw [ite_eq_left ok]; omega
    · rw [ite_eq_right ok]
      unfold enabled incoming at ok
      omega

theorem infinite_support_finite_counts :
    (¬ WordExplosive (background stripe)) ∧
    (∀ x t, count initial t x ≤ 1) ∧
    (∀ n : Nat, ∃ w, Legal initial w ∧ 1 ≤ visits w ((n:Int),0)) := by
  refine ⟨stripe_no,fun x t => Nat.le_trans (least_action line_upper t x) ?_,?_⟩
  · unfold line
    split <;> decide
  · exact fun n => (word_threshold_iff_count _ _ _).mpr ⟨_,forward n⟩

#print axioms infinite_support_finite_counts
end Arena.SemanticChecks
