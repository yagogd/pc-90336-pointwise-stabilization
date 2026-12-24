import Arena.FiniteUniform
import Arena.FinitePump

/-! A finite certificate of an unbounded repeatable sequence of seeds.
The half-plane monotonicity check includes the full translated field. -/

namespace Arena.Finite

open Alt Point

abbrev ShootCode := Int × Site × List Site × Nat × Nat

def periodTest (ns : List Site) (p q D : Nat) (c : Signed)
    (Y : Site) (r : Int) (v : Site) : Bool :=
  atlasAll (Y::ns) p q (D + atlasSize ns * radius v + r.natAbs + 1) fun x =>
    decide (r ≤ projection Y x → c x ≤ c (shift x v))

def shootTest (ns : List Site) (p q D : Nat) (c : Signed) (A : Region) (Y : Site)
    (w : ShootCode) : Bool :=
  periodTest ns p q D c Y w.1 w.2.1 &&
    pumpTest c A Y w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2

variable {ns : List Site} {p q D : Nat} {c : Signed} {A : Region} {Y v : Site} {r : Int}

theorem periodTest_iff (hp : 0 < p) (hq : 0 < q) (hc : Uniform ns p q D c) :
    periodTest ns p q D c Y r v = true ↔ ∀ x, r ≤ projection Y x → c x ≤ c (shift x v) := by
  let M := D + atlasSize ns * radius v + r.natAbs + 1
  have inv : Uniform (Y::ns) p q M
      (fun x => decide (r ≤ projection Y x → c x ≤ c (shift x v))) := by
    intro x y same
    have sub : ns ⊆ Y::ns := fun _ h => .tail _ h
    have e := (uniform_clip (r:=r) same (List.mem_cons_self (a:=Y)) (by unfold M; omega)).1
    have a := hc x y (same.weaken sub (by unfold M; omega))
    have d := (hc.translate hp hq v) x y (same.weaken sub (by unfold M; omega))
    dsimp only at d ⊢
    simp only [e,a,d]
  unfold periodTest
  rw [uniform_test inv hp hq]
  simp only [decide_eq_true_eq]

theorem shootTest_iff (hp : 0 < p) (hq : 0 < q) (hc : Uniform ns p q D c) :
    Shoots c (fun x => A x = true) Y ↔ ∃ w, shootTest ns p q D c A Y w = true := by
  constructor
  · rintro ⟨r,v,P,pump⟩
    obtain ⟨i,j,h⟩ := (pumpTest_iff pump.period).mp pump
    exact ⟨(r,v,P,i,j),Bool.and_eq_true_iff.mpr ⟨(periodTest_iff hp hq hc).mpr pump.period,h⟩⟩
  · rintro ⟨⟨r,v,P,i,j⟩,h⟩
    have pair := Bool.and_eq_true_iff.mp h
    have per := (periodTest_iff hp hq hc).mp pair.1
    exact ⟨r,v,P,(pumpTest_iff per).mpr ⟨i,j,pair.2⟩⟩

end Arena.Finite
