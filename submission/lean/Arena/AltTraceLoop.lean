import Arena.AltAtlasLeast
import Arena.PointEscape

/-! Any unbounded component in a strip, periodic in its tangent,
connects its basepoint to a farther translate in the same row. -/
namespace Arena.Alt.Trace
open Arena.Point Arena.Slope

variable {P Q : Site → Prop} {x y z X Y d : Site} {B k : Nat}

def Invariant (P : Site → Prop) (d : Site) : Prop :=
  ∀ x, P (shift x d) ↔ P x

theorem translate (a : Reach P x y) (d : Site) (h : ∀ z, P z → Q (shift z d)) :
    Reach Q (shift x d) (shift y d) := by
  induction a with
  | base e => exact .base (h _ e)
  | step _ e r ih => exact .step ih (adj_shift e _) (h _ r)

theorem Invariant.many (inv : Invariant P d) (n : Nat) :
    Invariant P (times n d) := by
  intro z
  induction n with
  | zero => simp [shift_O]
  | succ n ih =>
    rw [Int.natCast_succ,times_add,times_one,← shift_assoc,inv]
    exact ih

structure Run (P : Site → Prop) (X Y x d : Site) : Prop where
  forward : 0 < projection X d
  row : projection Y d = 0
  inv : Invariant P d
  path : Reach P x (shift x d)

theorem run_of_eq (per : Invariant P (times k X)) (pk : 0 < k)
    (nx : X ≠ O) (orth : projection Y X = 0) (det : determinant Y X ≠ 0)
    (a : Reach P x y) (c : Reach P x z) (ne : y ≠ z)
    (cong : Congruent (k*(projection X X).natAbs) y z)
    (eq : projection Y y = projection Y z) (le : projection X y ≤ projection X z) :
    ∃ d, Run P X Y x d := by
  obtain ⟨j,rfl⟩ := cong.step (Nat.dvd_refl _) pk nx det orth eq le
  let d := times (j*k : Nat) X
  have inv : Invariant P d := by
    have e : d = times j (times k X) := by
      simp only [d,times,Int.natCast_mul,Int.mul_assoc]
    rw [e]; exact per.many j
  have fwd : 0 < projection X d := by
    have h : projection X y < projection X (shift y d) :=
      by
        have e : projection X y ≠ projection X (shift y d) := fun h => ne (projection_injective det eq h)
        change projection X y ≤ projection X (shift y d) at le
        omega
    rw [projection_shift] at h; omega
  exact ⟨d,fwd,by rw [show projection Y d = _ from projection_sc Y (j*k : Nat) X,
      orth,Int.mul_zero],inv,c.trans (translate a.symm d (fun w h => (inv w).mpr h))⟩

def Escapes (P : Site → Prop) (x : Site) := ∀ n : Nat, ∃ y, Reach P x y ∧ n < radius y

theorem escaping_run (per : Invariant P (times k X)) (pk : 0 < k)
    (nx : X ≠ O) (orth : projection Y X = 0) (det : determinant Y X ≠ 0)
    (bd : ∀ z, P z → (projection Y z).natAbs ≤ B) (big : Escapes P x) :
    ∃ d, Run P X Y x d := by
  let m := k*(projection X X).natAbs
  have pm : 0 < m := Nat.mul_pos pk (by have := self_pos nx; omega)
  obtain ⟨y,hy,rep⟩ := unbounded_strip_key (P:=Reach P x) (X:=Y) pm pm
    ⟨-(B:Int),fun z h => by have := bd z h.finish; omega⟩
    ⟨B,fun z h => by have := bd z h.finish; omega⟩
    (fun z => radius z) (fun M => by
      obtain ⟨z,hz,far⟩ := big M.toNat
      exact ⟨z,hz,by omega⟩)
  obtain ⟨z,hz,e,r,far⟩ := rep (radius y + 1)
  have ne : y ≠ z := by intro h; rw [h] at far; omega
  have con : Congruent m z y := Congruent.of_residues pm
    (Int.ofNat_inj.mp (congrArg Prod.fst e)) (Int.ofNat_inj.mp (congrArg Prod.snd e))
  rcases Int.le_total (projection X y) (projection X z) with le|le
  · exact run_of_eq per pk nx orth det hy hz ne con.symm r.symm le
  · exact run_of_eq per pk nx orth det hz hy ne.symm con r le

end Arena.Alt.Trace
