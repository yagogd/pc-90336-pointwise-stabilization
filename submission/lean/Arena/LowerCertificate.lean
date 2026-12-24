import Arena.Core

/-!
A short certificate for a lower bound on every stabilizer. Each entry
contains a proposed number of topplings and a priority. The priorities
can be obtained from the last toppling times in a finite run. There is
no need to trust the run or to supply it to the verifier.
-/
namespace Arena.LowerCertificate

def hits (a : Nat) := (a / 2048) % 4096
def priority (a : Nat) := a % 2048

def credit (s a : Nat) : Nat :=
  hits a + if priority a < priority s then 1 else 0

def Certified (h v : Field) : Prop := ∀ x, hits (v x) = 0 ∨
  4 * hits (v x) + 4 ≤ h x +
    (credit (v x) (v (E x)) + credit (v x) (v (W x)) +
     credit (v x) (v (N x)) + credit (v x) (v (S x)))

/-- Remove one unit of uniform slack. The strict priorities allow us to
claim an extra unit from neighbours where that unit has already been
removed. Equal priorities do not receive this credit. -/
theorem remove_one {h v u : Field} (cert : Certified h v) (stable : Stabilizer h u)
    (n : Nat) (prior : ∀ x, hits (v x) ≤ u x + (n+1)) :
    ∀ x, hits (v x) ≤ u x + n := by
  intro x
  induction x using (measure (fun y => priority (v y))).wf.induction with
  | h x ih =>
    rcases cert x with hx | hx
    · exact hx.symm ▸ Nat.zero_le _
    have c (y : Site) : credit (v x) (v y) ≤ u y + (n+1) := by
      unfold credit
      split
      · rename_i earlier
        have := ih y earlier
        omega
      · simpa only [Nat.add_zero] using prior y
    have e := c (E x)
    have w := c (W x)
    have a := c (N x)
    have b := c (S x)
    have s := stable x
    unfold incoming at s
    omega

theorem lower {h v u : Field} (cert : Certified h v) (stable : Stabilizer h u) :
    ∀ x, hits (v x) ≤ u x := by
  have clear (n : Nat) (bound : ∀ x, hits (v x) ≤ u x + n) : ∀ x, hits (v x) ≤ u x := by
    induction n with
    | zero => exact bound
    | succ n ih => exact ih (remove_one cert stable n bound)
  apply clear 4096
  intro x
  exact Nat.le_trans (Nat.le_of_lt (Nat.mod_lt _ (by decide : 0 < 4096)))
    (Nat.le_add_left _ _)

end Arena.LowerCertificate
