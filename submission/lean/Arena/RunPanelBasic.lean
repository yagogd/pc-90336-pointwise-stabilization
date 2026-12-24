import Arena.FinitePanels

/-! Finite certificate decisions. Delayed arguments keep the unused
branch and the rest of a failed conjunction out of the computation. -/
namespace Arena.Runtime.Panel

open Arena.Finite Arena.Point Arena.Slope

@[inline] def conj {P Q : Prop} (p : Decidable P) (next : Unit → Decidable Q) :
    Decidable (P ∧ Q) :=
  match p with
  | .isFalse no => .isFalse (fun h => no h.1)
  | .isTrue hp =>
    match next () with
    | .isFalse no => .isFalse (fun h => no h.2)
    | .isTrue hq => .isTrue ⟨hp,hq⟩

@[inline] def disj {P Q : Prop} (p : Decidable P) (next : Unit → Decidable Q) :
    Decidable (P ∨ Q) :=
  match p with
  | .isTrue hp => .isTrue (.inl hp)
  | .isFalse np =>
    match next () with
    | .isFalse nq => .isFalse (fun h => h.elim np nq)
    | .isTrue hq => .isTrue (.inr hq)

def jump (b : Field) (p q : Nat) (v X Y : Site) (d : Nat) (w : JumpWitness) :
    Decidable (PanelVerify.jump b p q v X Y d w) := by
  unfold PanelVerify.jump Point.OnGrid Point.Rim
  dsimp only
  refine conj inferInstance fun _ => ?_
  refine conj inferInstance fun _ => ?_
  refine conj inferInstance fun _ => ?_
  refine conj ?_ fun _ => ?_
  · split <;> infer_instance
  refine conj inferInstance fun _ => ?_
  refine conj inferInstance fun _ => ?_
  refine conj inferInstance fun _ => ?_
  infer_instance

def way (c : Field) (p q : Nat) (f : Signed) (X Y : Site) (B : Nat)
    (test : (n : Site) → Decidable (Coercive (Cone X Y) f n)) :
    Decidable (PanelVerify.way c p q f X Y B) := by
  unfold PanelVerify.way
  refine disj inferInstance fun _ => ?_
  refine disj ?_ fun _ => ?_
  · refine conj (test X) fun _ => ?_
    refine conj inferInstance fun _ => ?_
    exact disj (test Y) (fun _ => inferInstance)
  exact conj (test Y) (fun _ => inferInstance)

def pins (xs : Table) (X Y : Site) (M : Int) :
    Decidable (∀ x ∈ sources xs, projection X x ≤ M ∧ projection Y x ≤ M) := by
  infer_instance

#print axioms jump
#print axioms way
#print axioms pins
end Arena.Runtime.Panel
