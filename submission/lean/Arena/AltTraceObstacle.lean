import Arena.AltTraceTransfer
import Arena.PointWedge

/-! A capped maximizer on an arbitrary stable phase reduces exactly
to the natural least majorant of a finite obstacle. -/
namespace Arena.Alt.Trace
open Arena.Point Arena.Slope

variable {b c a u : Field} {xs : List (Site × Nat)} {h f : Signed}
    {p q : Nat} {m : Int}

theorem cap_phase (phase : PhaseData b c p q f) (m : Int) :
    Good b (fun x => f x + m - u x) ↔ Stabilizer c u := by
  constructor
  · intro h x
    have := h x
    have := phase.residual x
    simp only [At,res,incoming] at *
    omega
  · intro h x
    have := h x
    have := phase.residual x
    simp only [At,res,incoming] at *
    omega

def obstacle (xs : List (Site × Nat)) (a : Field) (f : Signed) (m : Int) : Field :=
  fun x => if x ∈ Finite.sources xs then (f x + m - a x).toNat else 0

theorem obstacle_support (x : Site) (h : obstacle xs a f m x ≠ 0) : x ∈ Finite.sources xs :=
  Classical.byContradiction (fun e => h (by simp [obstacle,e]))

theorem obstacle_pin :
    (∀ x, obstacle xs a f m x ≤ u x) ↔
      Finite.Capped (Finite.sources xs) a (fun x => f x + m - u x) := by
  constructor
  · intro h x hx
    have lt := h x
    simp only [obstacle,hx,↓reduceIte] at lt
    dsimp only
    omega
  · intro h x
    unfold obstacle
    split
    next hx => have z := h x hx; dsimp only at z; omega
    next => omega

theorem obstacle_max (phase : PhaseData b c p q f)
    (least : LeastMajorant c (obstacle xs a f m) u) :
    Maximal b xs a (fun x => f x + m) (fun x => f x + m - u x) := by
  refine ⟨(cap_phase phase _).mpr least.1.1,obstacle_pin.mp least.1.2,fun _ => by omega,?_⟩
  intro v hv pin cv x
  let w (y : Site) := (f y+m-v y).toNat
  have eq : (fun y => f y+m-w y) = v := by
    funext y
    have := cv y; unfold w; omega
  have st : Stabilizer c w := (cap_phase phase m).mp (eq.symm ▸ hv)
  have wf : ∀ y, obstacle xs a f m y ≤ w y := obstacle_pin.mpr (by rw [eq]; exact pin)
  have := least.2 w ⟨st,wf⟩ x
  have a := congrFun eq x
  omega

theorem bounded_zero (phase : PhaseData b c p q f) (af : Affine p q O f) :
    ∃ B : Nat, ∀ x, (f x).natAbs ≤ B := by
  obtain ⟨B,hB⟩ := finite_label phase.hp phase.hq f
  refine ⟨B,fun x => ?_⟩
  rw [af.expand phase.hp phase.hq x,dot_symm,dot_zero,Int.add_zero]
  exact hB x

theorem dominate (phase : PhaseData b c p q f) (af : Affine p q O f)
    (hh : Physical b h) (pin : Finite.Capped (Finite.sources xs) a h) :
    ∃ m u K, LeastMajorant c (obstacle xs a f m) u ∧ (∀ x, u x ≤ K) ∧
      Maximal b xs a (fun x => f x + m) (fun x => f x + m - u x) ∧
      Physical b (fun x => f x + m - u x) ∧ ∀ x, h x ≤ f x + m - u x := by
  obtain ⟨B,bound⟩ := bounded_zero phase af
  obtain ⟨L,high⟩ := hh.2
  let m := L+B
  have cap (x : Site) : h x ≤ f x+m := by have := high x; have := bound x; unfold m; omega
  have small (x : Site) : obstacle xs a f m x ≤ (B+(m:Int)).toNat := by
    have := bound x
    unfold obstacle
    split <;> omega
  obtain ⟨u,least,_,hi⟩ := obstacle_bounded phase.stable small
  have max' := obstacle_max phase least
  exact ⟨m,u,_,least,hi,max',⟨max'.good,B+m,fun x => by have := bound x; dsimp only; omega⟩,
    max'.fixed h hh.1 pin cap⟩

end Arena.Alt.Trace
