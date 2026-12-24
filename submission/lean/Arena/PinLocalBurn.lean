import Arena.PinRelax
import Arena.PointConeDone

/-! In the interior of a full sector elimination agrees with ordinary
binary closure. For the reverse inclusion, even at the boundary, one
may give every optional site immunity to activation. -/

namespace Arena.Exterior
open Arena.Point Arena.Slope

noncomputable def guard (c : Signed) (B : Set) : Signed := by
  classical
  exact fun x => if B x then c x else -1

def Frontier (U : Set) (X Y : Site) (r : Int) : Set :=
  fun x => U x ∧ (projection X x ≤ r ∨ projection Y x ≤ r)

def Deep (U : Set) (X Y : Site) :=
  ∀ R : Int, ∃ x, U x ∧ R < projection X x ∧ R < projection Y x

variable {c d : Signed} {A B E T F : Set} {P Q L : List Site} {x y X Y : Site} {r : Int}

theorem trivial_quota (le : d x ≤ -1) (T : Set) : SQuota d T x := by
  have := off_le_one T (Arena.E x)
  have := off_le_one T (W x)
  have := off_le_one T (N x)
  have := off_le_one T (S x)
  unfold SQuota incoming
  omega

theorem Burn.closed (free : ¬ Burn c A B E x)
    (low : d x ≤ -1 ∨ (B x ∧ d x = c x)) :
    SQuota d (fun y => ¬ Burn c A B E y) x := by
  classical
  rcases low with h|⟨bx,h⟩
  · exact trivial_quota h _
  let P := [Arena.E x,W x,N x,S x].filter (fun z => decide (Burn c A B E z))
  have mem (z) : z ∈ P ↔ Adj x z ∧ Burn c A B E z := by
    simp [P,Adj]
  obtain ⟨U,ux,_,avoid,quota⟩ := Burn.out (P:=P) (fun z hz => ((mem z).mp hz).2) bx free
  unfold SQuota
  rw [h]
  exact (quota _ ux (.inl rfl)).mono (fun z e hz burned => avoid z hz ((mem z).mpr ⟨e,burned⟩))

theorem Burn.fire (seed : ∀ y, F y → Burn c A B E y)
    (low : ∀ z, d z ≤ -1 ∨ (B z ∧ d z = c z)) (fire : Fire d F x) : Burn c A B E x := by
  apply Classical.byContradiction
  exact fire (fun y => ¬ Burn c A B E y) (fun z hz s => hz (seed z s))
    (fun z hz _ => Burn.closed hz (low z))

theorem guard_value (c : Signed) (B : Set) (x : Site) :
    guard c B x ≤ -1 ∨ (B x ∧ guard c B x = c x) := by
  unfold guard
  split
  · exact .inr ⟨by assumption,rfl⟩
  · exact .inl (Int.le_refl _)

theorem Run.local_fire (run : Run c A B E L)
    (inside : ∀ v, r < projection X v → r < projection Y v →
      ∀ y, y = v ∨ Adj v y → B y ∧ ¬ A y)
    (x : Site) (mem : x ∈ L) :
    Fire (guard c B) (Frontier (Burn c A B E) X Y r) x := by
  induction L generalizing x with
  | nil => cases mem
  | cons z L ih =>
    have bz : Burn c A B E z := ⟨_,run,List.mem_cons_self ..⟩
    rw [Run] at run
    rcases List.mem_cons.mp mem with rfl|e
    · by_cases lo : projection X x ≤ r ∨ projection Y x ≤ r
      · exact Grow.seed ⟨bz,lo⟩
      apply Classical.byContradiction
      intro un
      let F := Fire (guard c B) (Frontier (Burn c A B E) X Y r)
      let T : Set := fun y => (y = x ∨ Adj x y) ∧ ¬ F y
      have ok (y) (ty : T y) : B y ∧ ¬ A y := inside x (by omega) (by omega) y ty.1
      refine run.2.2 ⟨T,⟨.inl rfl,un⟩,⟨fun y ty => ⟨(ok y ty).2,.inl (ok y ty).1⟩,
        0,fun y _ ty => (ok y ty).1⟩,fun y ty e => ty.2 (ih run.1 _ e),?_⟩
      intro y ty why
      have := why.resolve_right (fun k => k (ok y ty).1)
      subst y
      have q := (Grow.out un trivial).mono (Q:=T) (fun _ e h => ⟨.inr e,h⟩)
      simp only [SQuota,guard,ite_eq_left run.2.1] at q
      exact q
    · exact ih run.1 x e

end Arena.Exterior
