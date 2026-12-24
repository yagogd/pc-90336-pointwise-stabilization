import Std

/-! Four physical edges, cumulative emissions and a parallel clock on the infinite plane. -/
namespace Arena

abbrev Site := Int × Int
abbrev Field := Site → Nat
def O : Site := (0, 0)
def E (x : Site) : Site := (x.1 + 1, x.2)
def W (x : Site) : Site := (x.1 - 1, x.2)
def N (x : Site) : Site := (x.1, x.2 + 1)
def S (x : Site) : Site := (x.1, x.2 - 1)
def incoming (v : Field) (x : Site) : Nat := v (E x) + v (W x) + v (N x) + v (S x)
def enabled (b v : Field) (x : Site) : Prop := 4 * v x + 4 ≤ b x + incoming v x
instance (b v : Field) (x : Site) : Decidable (enabled b v x) := by
  unfold enabled
  infer_instance
def step (b v : Field) : Field := fun x => if enabled b v x then v x + 1 else v x
def count (b : Field) : Nat → Field
  | 0 => fun _ => 0
  | t + 1 => step b (count b t)
def Stabilizer (b v : Field) : Prop := ∀ x, b x + incoming v x ≤ 4 * v x + 3
def InfiniteAt (b : Field) (x : Site) : Prop := ∀ k : Nat, ∃ t : Nat, k ≤ count b t x
def Explodes (b : Field) : Prop := ∀ x, InfiniteAt b x
def add (b : Field) (s : Site) (m : Nat) : Field := fun x => b x + if x = s then m else 0
def Explosive (b : Field) : Prop := ∃ m : Nat, 0 < m ∧ Explodes (add b O m)
def Stable (b : Field) : Prop := ∀ x, b x ≤ 3
theorem incoming_mono {u v : Field} (h : ∀ x, u x ≤ v x) (x : Site) :
    incoming u x ≤ incoming v x :=
  Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (h (E x)) (h (W x))) (h (N x))) (h (S x))
theorem count_succ_ge (b : Field) (t : Nat) (x : Site) : count b t x ≤ count b (t+1) x := by
  simp only [count, step]
  split <;> omega
theorem count_mono (b : Field) {s t : Nat} (h : s ≤ t) (x : Site) :
    count b s x ≤ count b t x := by
  induction h with
  | refl => exact Nat.le_refl _
  | step h ih => exact Nat.le_trans ih (count_succ_ge b _ x)
end Arena
