import Arena.Torus
import Arena.Representatives

/-! The two-by-three example in Lupercio, §9. We use a single unbounded
integer potential instead of a separate induction for each wave. It
transports any hypothetical stabilizer in the required direction. -/
namespace Arena.Six
open Arena.Torus

def table : Input := (1,2,[[3,2,3],[3,3,0]])
def source : Site := (1,0)

def base (x : Site) : Nat :=
  if x.2 % 3 = 0 then 3
  else if x.2 % 3 = 1 then (if x.1 % 2 = 0 then 2 else 3)
  else if x.1 % 2 = 0 then 3 else 0

def front (x : Site) : Nat :=
  if 0 < x.2 then base x
  else if x.2 % 3 = 0 then (if x.1 % 2 = 0 then 3 else 2)
  else if x.2 % 3 = 1 then 3
  else if x.1 % 2 = 0 then 0 else 3

def cost (x : Site) : Nat :=
  if x.1 % 2 = 0 then ((1-x.2)/3).toNat else ((2-x.2)/3).toNat

def top (x : Site) : Nat :=
  if 0 ≤ x.2 ∨ x.2 = -1 ∧ x.1 % 2 = 0 then 1 else 0

theorem raw_table : raw table = base := by
  funext x
  obtain ⟨i,j⟩ := x
  have h : i % 2 = 0 ∨ i % 2 = 1 := by omega
  have k : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
  change (([[3,2,3],[3,3,0]] : List (List Nat)).getD (i % 2).toNat []).getD
    (j % 3).toNat 0 = base (i,j)
  rcases h with h | h <;> rcases k with k | k | k <;> simp [base,h,k]

theorem stable_base : Stable base := by
  intro x
  unfold base
  repeat' split <;> try decide

theorem decoded : background table = base :=
  (decode_stable (a:=table) (raw_table.symm ▸ stable_base)).trans raw_table

theorem single : Stabilizer (add base source 1) top := by
  rintro ⟨i,j⟩
  by_cases eq : (i,j) = source
  · rw [eq]; decide
  simp only [add,ite_eq_right eq,Nat.add_zero,base,top,incoming,E,W,N,S]
  grind

theorem translates : Represents front base cost := by
  rintro ⟨i,j⟩
  simp only [front,base,cost,incoming,E,W,N,S]
  have e : (i + 1) % 2 = 0 ↔ ¬ i % 2 = 0 := by omega
  have w : (i - 1) % 2 = 0 ↔ ¬ i % 2 = 0 := by omega
  simp only [e,w]
  by_cases a : i % 2 = 0 <;> simp only [a,↓reduceIte,not_true_eq_false,not_false_eq_true] <;>
    (repeat' split) <;> omega

theorem transport {u : Field} (h : Stabilizer (add base source 2) u) :
    Stabilizer (add front source 2) (fun x => cost x + u x) := by
  intro x
  have balance := translates x
  have hx := h x
  simp only [incoming,add] at hx balance ⊢
  omega

#print axioms single
#print axioms transport
end Arena.Six
