import Arena.FiniteUniform
import Arena.AltAtlasSide
import Arena.PointGrow
import Arena.PointSink

/-! Local occupancy constraints with a prescribed exterior mask.
The perturbation has finite support. Its sites are confined to a disk
and finitely many strips, whose redundant or zero normals are allowed. -/

namespace Arena.Finite

open Point

def Exceptions (ms : List Site) (r : Nat) (x : Site) : Prop :=
  radius x ≤ r ∨ ∃ n ∈ ms, n ≠ O ∧ (projection n x).natAbs ≤ r

def MaskChange (c : Signed) (A B : Region) (ms : List Site) (r : Nat) : Prop :=
  ∃ T : Site → Prop, (∃ x, T x) ∧
    (∀ x, T x → A x ≠ true ∧ SQuota c T x) ∧
    (∀ x, ¬ Exceptions ms r x → (T x ↔ B x = true)) ∧
    ∃ R : Nat, ∀ x, R < radius x → (T x ↔ B x = true)

def MaskRequest (c : Signed) (A B req : Region) (ms : List Site) (r : Nat) : Prop :=
  ∃ T : Site → Prop, (∃ x, T x ∧ req x = true) ∧
    (∀ x, T x → A x ≠ true ∧ SQuota c T x) ∧
    (∀ x, ¬ Exceptions ms r x → (T x ↔ B x = true)) ∧
    ∃ R : Nat, ∀ x, R < radius x → (T x ↔ B x = true)

theorem maskRequest_all (c : Signed) (A B : Region) (ms : List Site) (r : Nat) :
    MaskRequest c A B (fun _ => true) ms r ↔ MaskChange c A B ms r := by
  simp only [MaskRequest,MaskChange,and_true]

namespace Mask

open Alt Slope

structure Fit (c : Signed) (A B : Region) (ms : List Site) (r : Nat) (T : Site → Prop) : Prop where
  localTest : ∀ x, T x → A x ≠ true ∧ SQuota c T x
  fixed : ∀ x, ¬ Exceptions ms r x → (T x ↔ B x = true)
  finite : ∃ R : Nat, ∀ x, R < radius x → (T x ↔ B x = true)

structure Data (ns : List Site) (p q D : Nat) (c : Signed) (A B : Region) : Prop where
  hp : 0 < p
  hq : 0 < q
  hc : Uniform ns p q D c
  ha : Uniform ns p q D A
  hb : Uniform ns p q D B

def basis (ns ms : List Site) : List Site := E O :: N O :: (ns ++ ms)
def depth (D r : Nat) := D+r+1
def size (ns ms : List Site) := atlasSize (basis ns ms)
def lineWidth (L r : Nat) := L*r+L
def limit (L W d : Nat) := L*((L+L)*(W+L+d+L*L))+1
def floorCut (L W d : Nat) := limit L W d + L

def energy (x : Site) := x.1.natAbs*x.1.natAbs + x.2.natAbs*x.2.natAbs

variable {ns ms : List Site} {p q D r L d W k R : Nat} {n m X x y z : Site}
  {c : Signed} {A B : Region} {T : Site → Prop}

theorem change_iff : MaskChange c A B ms r ↔ ∃ T x, Fit c A B ms r T ∧ T x := by
  constructor
  · rintro ⟨T,⟨x,hx⟩,ok,fixed,fin⟩
    exact ⟨T,x,⟨ok,fixed,fin⟩,hx⟩
  · rintro ⟨T,x,h,hx⟩
    exact ⟨T,⟨x,hx⟩,h.localTest,h.fixed,h.finite⟩

theorem request_iff {req : Region} :
    MaskRequest c A B req ms r ↔ ∃ T x, Fit c A B ms r T ∧ T x ∧ req x = true := by
  constructor
  · rintro ⟨T,⟨x,hx,re⟩,ok,fixed,fin⟩
    exact ⟨T,x,⟨ok,fixed,fin⟩,hx,re⟩
  · rintro ⟨T,x,h,hx,re⟩
    exact ⟨T,⟨x,hx,re⟩,h.localTest,h.fixed,h.finite⟩

theorem basis_left : ns ⊆ basis ns ms :=
  fun _ h => .tail _ (.tail _ (List.mem_append_left _ h))

theorem basis_right : ms ⊆ basis ns ms :=
  fun _ h => .tail _ (.tail _ (List.mem_append_right _ h))

theorem same_small (s : Same (basis ns ms) p q d x y) (small : radius x < d) : x = y := by
  unfold radius at small
  have a := s.2.2 (E O) (.head _)
  have b := s.2.2 (N O) (.tail _ (.head _))
  simp only [projection,E,N,O,Int.zero_add,Int.zero_mul,Int.one_mul,Int.add_zero] at a b
  exact Prod.ext (clip_small a (by omega)) (clip_small b (by omega))

theorem same_disk (s : Same (basis ns ms) p q d x y) (hr : r < d) :
    radius x ≤ r ↔ radius y ≤ r := by
  constructor
  · intro h
    rwa [← same_small s (by omega)]
  · intro h
    rwa [← same_small s.symm (by omega)]

theorem same_exceptions (s : Same (basis ns ms) p q d x y) (hr : r < d) :
    Exceptions ms r x ↔ Exceptions ms r y := by
  unfold Exceptions
  rw [same_disk s hr]
  exact or_congr Iff.rfl (exists_congr fun _ =>
    and_congr_right fun h => and_congr_right fun _ => uniform_strip s (basis_right h) hr)

theorem radius_energy (x : Site) : radius x ≤ energy x := by
  have sq (n : Nat) : n ≤ n*n := by
    cases n with
    | zero => exact Nat.le_refl _
    | succ n => simpa only [Nat.one_mul] using Nat.mul_le_mul_right (n+1) (Nat.succ_pos n)
  exact Nat.add_le_add (sq _) (sq _)

theorem energy_cast (x : Site) : (energy x:Int) = projection x x := by
  have sq (a : Int) : (a.natAbs:Int)*a.natAbs = a*a := by
    by_cases h : 0 ≤ a
    · rw [show (a.natAbs:Int) = a by omega]
    · rw [show (a.natAbs:Int) = -a by omega,Int.neg_mul_neg]
  simp only [energy,Int.natCast_add,Int.natCast_mul,sq,projection]

theorem energy_le (h : radius x ≤ R) : energy x ≤ R*R := by
  have le := Nat.le_trans (projection_size x x) (Nat.mul_le_mul h h)
  rw [← energy_cast,Int.natAbs_natCast] at le
  exact le

theorem growth (pos : 0 < projection X x) (hk : 0 < k) :
    energy x < energy (shift x (times k X)) := by
  let z := times k X
  have le : 0 ≤ projection z z := by rw [← energy_cast]; omega
  have inc : 0 < projection z x := by
    change 0 < dot (times k X) x
    rw [dot_left]
    exact Int.mul_pos (by omega) pos
  have eq : projection (shift x z) (shift x z) =
      projection x x + projection z x + projection z x + projection z z := by
    simp only [projection,shift]
    grind
  change energy x < energy (shift x z)
  have := energy_cast x
  have := energy_cast (shift x z)
  omega

theorem Fit.far (h : Fit c A B ms r T) : ∃ R : Nat, ∀ x, R < energy x → (T x ↔ B x = true) := by
  obtain ⟨R,far⟩ := h.finite
  exact ⟨R*R,fun x hx => far x (Nat.lt_of_not_ge (fun e => Nat.not_le_of_lt hx (energy_le e)))⟩

end Mask
end Arena.Finite
