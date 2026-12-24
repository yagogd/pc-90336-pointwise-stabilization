import Arena.RunLogic
import Arena.FiniteAtlas
import Arena.FiniteTables

/-! A direct positive-entry query for an atlas. Its formula follows the
rows of the actual table in order, preserving first-match priority even
on repeated or inconsistent representatives. No bound on a complete
set of representatives, nor positivity of the periods, is needed. -/
namespace Arena.Runtime
open Arena.Presburger (Env)
open Arena.Finite Arena.Alt

variable {ns : List Site} {P Q D : Nat} {s y : Site} {w : Table}

private theorem read_zero :
    ((¬ Same ns P Q D s y) ∧ 0 < atlasRead ns P Q D w s) ↔
      0 < atlasRead ns P Q D ((y,0)::w) s := by
  rw [← sameTest_iff]
  simp only [atlasRead,List.foldr_cons]
  cases sameTest ns P Q D s y <;> simp

private theorem read_pos (n : Nat) :
    (Same ns P Q D s y ∨ 0 < atlasRead ns P Q D w s) ↔
      0 < atlasRead ns P Q D ((y,n+1)::w) s := by
  rw [← sameTest_iff]
  simp only [atlasRead,List.foldr_cons]
  cases sameTest ns P Q D s y <;> simp

def positiveRead {x : Env → Site} (same : ∀ z, Rel (fun ρ => Same ns P Q D (x ρ) z)) :
    (t : Table) → Rel (fun ρ => 0 < atlasRead ns P Q D t (x ρ))
  | [] => Rel.param ((0 : Nat) < 0)
  | (z,0)::t => ((same z).not.and (positiveRead same t)).congr (fun _ => read_zero)
  | (z,n+1)::t => ((same z).or (positiveRead same t)).congr (fun _ => read_pos n)

#print axioms positiveRead
end Arena.Runtime
