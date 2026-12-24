import Arena.FinitePresburger

/-! Division-free substitution of an affine numerator and a positive
natural denominator. A separate literal enforces the integrality of
the substituted value. Moduli must be scaled with the numerator. -/

namespace Arena.Presburger

abbrev Candidate := Nat × Form

def coeff (i : Nat) (l : Lit) : Int := Linear.coef i l.2
def rest (i : Nat) (l : Lit) : Form := (Linear.drop i l.2).2

def replace (i : Nat) (w : Candidate) (l : Lit) : Lit :=
  (w.1*l.1,l.2.1,Linear.add (Linear.scale (coeff i l) w.2) (Linear.scale w.1 (rest i l)))

def attempt (i : Nat) (c : Clause) (w : Candidate) : Clause :=
  (w.1,true,w.2) :: c.map (replace i w)

variable {ρ : Env} {x y : Int} {i d m : Nat} {w : Candidate} {l : Lit} {c : Clause}

theorem value_put (l : Lit) (ρ : Env) (i : Nat) (x : Int) :
    value l.2.2 (put ρ i x) = coeff i l*x + value (rest i l) ρ := by
  have eq : Linear.assign ρ i x 1 = put ρ i x := by
    funext j
    simp only [Linear.assign,put,Int.one_mul]
  simpa only [value,coeff,rest,eq,Int.one_mul] using Linear.val_assign i l.2 1 ρ x 1

theorem atom_scale (hd : 0 < d) :
    Atom (d*m) (d*x) ↔ Atom m x := by
  have h : (0:Int) < d := by omega
  by_cases hm : m = 0
  · rw [hm,Nat.mul_zero,atom_zero,atom_zero]
    exact ⟨fun le => Int.le_of_mul_le_mul_left (by simpa only [Int.mul_zero] using le) h,
      Int.mul_nonneg (Int.le_of_lt h)⟩
  · rw [atom_mod (Nat.mul_pos hd (by omega)),atom_mod (by omega),Int.natCast_mul]
    exact Int.mul_dvd_mul_iff_left (by omega)

theorem value_replace (eq : value w.2 ρ = w.1 * x) :
    value (replace i w l).2.2 ρ = w.1 * value l.2.2 (put ρ i x) := by
  simp only [replace,value_add,value_scale,eq,value_put,Int.mul_add,Int.mul_left_comm (coeff i l) (w.1:Int)]

theorem holds_replace (hd : 0 < w.1) (eq : value w.2 ρ = w.1 * x) :
    Holds (replace i w l) ρ ↔ Holds l (put ρ i x) := by
  unfold Holds
  rw [value_replace eq]
  exact iff_congr Iff.rfl (atom_scale hd)

theorem valid_attempt (hd : 0 < w.1) :
    Valid (attempt i c w) ρ ↔
      ∃ x, value w.2 ρ = w.1*x ∧ Valid c (put ρ i x) := by
  rw [attempt,valid_cons,holds_pos,atom_mod hd]
  constructor
  · rintro ⟨⟨x,eq⟩,ok⟩
    exact ⟨x,eq,fun l hl =>
      (holds_replace hd eq).mp (ok _ (List.mem_map.mpr ⟨l,hl,rfl⟩))⟩
  · rintro ⟨x,eq,ok⟩
    refine ⟨⟨x,eq⟩,fun l hl => ?_⟩
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hl
    exact (holds_replace hd eq).mpr (ok k hk)

end Arena.Presburger
