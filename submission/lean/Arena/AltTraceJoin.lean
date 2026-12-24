import Arena.AltTraceComplete
import Arena.PinPanel

/-! Raise the selected plain panels. Their maximum is locally realizable,
differs from the original field by the prescribed bit in the exterior,
and satisfies the same type of additive support bound. -/
namespace Arena.Alt.Trace
open Arena.Point Arena.Slope Arena.Pinned Arena.Finite

structure Joinable (b : Field) (p q : Nat) (V : List Site) (H : Signed) (e : Panel) : Prop where
  aff : Affine p q e.v e.f
  loc : Local b e.f
  fix : Fixed H e.f e.m e.X e.Y
  low : Exterior (fun x => e.f x + e.m ≤ H x)
  cone : ∀ x, Cone e.X e.Y 0 x ↔ MaxAt V e.v (liftSlope p q x)
  det : determinant e.X e.Y ≠ 0

def joined (H : Signed) : List Panel → Signed
  | [] => H
  | e::L => fun x => max (joined H L x) (e.f x + e.m + 1)

def base (H : Signed) (L : List Panel) : Region :=
  fun x => L.any (fun e => decide (H x = e.f x + e.m))

variable {b : Field} {p q K : Nat} {V : List Site} {L : List Panel} {H : Signed} {e : Panel}

theorem joined_ge (H : Signed) (L : List Panel) (x : Site) : H x ≤ joined H L x := by
  induction L with
  | nil => exact Int.le_refl _
  | cons e L ih => exact Int.le_trans ih (Int.le_max_left ..)

theorem joined_ge_panel (H : Signed) (mem : e ∈ L) (x : Site) :
    e.f x + e.m + 1 ≤ joined H L x := by
  induction L with
  | nil => contradiction
  | cons f L ih =>
    rcases List.mem_cons.mp mem with rfl|m
    · exact Int.le_max_right ..
    exact Int.le_trans (ih m) (Int.le_max_left ..)

theorem joined_le {x : Site} {a : Int} (low : H x ≤ a)
    (all : ∀ e ∈ L, e.f x + e.m + 1 ≤ a) : joined H L x ≤ a := by
  induction L with
  | nil => exact low
  | cons e L ih =>
    simp only [joined]
    have := ih (fun _ m => all _ (.tail _ m))
    have := all _ List.mem_cons_self
    omega

theorem joined_local (join : ∀ e ∈ L, Joinable b p q V H e) (h : Local b H) :
    Local b (joined H L) := by
  induction L with
  | nil => exact h
  | cons e L ih =>
    exact (ih (fun _ m => join _ (.tail _ m))).join
      (((join _ List.mem_cons_self).loc.plus e.m).plus 1)

theorem joined_base (join : ∀ e ∈ L, Joinable b p q V H e) :
    Exterior (fun x => joined H L x = marked H (base H L) x) := by
  induction L with
  | nil => exact ⟨0,fun x _ => by simp [joined,base,marked]⟩
  | cons e L ih =>
    apply ((ih (fun _ m => join _ (.tail _ m))).both (join _ List.mem_cons_self).low).imp
    rintro x ⟨eq,low⟩
    simp only [joined,eq]
    have b : base H (e::L) x = (decide (H x = e.f x + e.m) || base H L x) := rfl
    unfold marked
    rw [b]
    by_cases tied : H x = e.f x + e.m <;> cases a : base H L x <;> simp [tied] <;> omega

theorem near_of_bits {F : Signed} {bits : Region} (near : NearHull p q V H K)
    (eq : Exterior (fun x => F x = marked H bits x)) : ∃ B, NearHull p q V F B := by
  obtain ⟨T,eq⟩ := eq
  let err (x : Site) := ((p:Int)*q*F x - support (lifted p q V) x).natAbs
  obtain ⟨B,bd⟩ := bound_list err (fortSquare T)
  refine ⟨B+K+p*q,?_⟩
  intro x
  by_cases small : radius x ≤ T
  · have cmp := bd _ (radius_mem small)
    change err x ≤ _
    omega
  have cmp := near x
  rw [eq x (by omega),marked]
  cases h : bits x <;> simp only [Bool.toNat_false,Bool.toNat_true,Int.natCast_zero,
    Int.natCast_one,Int.add_zero,Int.mul_add,Int.mul_one,← Int.natCast_mul] at cmp ⊢ <;> omega

theorem joined_near (join : ∀ e ∈ L, Joinable b p q V H e) (near : NearHull p q V H K) :
    ∃ B, NearHull p q V (joined H L) B :=
  near_of_bits near (joined_base join)

#print axioms joined_local
#print axioms joined_base
#print axioms joined_near
end Arena.Alt.Trace
