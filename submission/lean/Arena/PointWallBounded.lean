import Arena.PointWallEntry
import Arena.FiniteGrow

/-! Bounded paths and their exact realization by a unit-neighbour
growth rule. The target predicate may depend on the starting point. -/
namespace Arena.Pinned

open Arena.Slope Arena.Point

inductive Route (P : Site → Prop) : Nat → Site → Site → Prop
  | here {n x} : P x → Route P n x x
  | step {n x y z} : P x → Adj x y → Route P n y z → Route P (n+1) x z

def Finds (P : Site → Prop) (T : Site → Site → Prop) (n : Nat) (x : Site) : Prop :=
  ∃ y, Route P n x y ∧ T x y

variable {P Q : Site → Prop} {T : Site → Site → Prop} {x y z u : Site} {n m : Nat}

theorem Route.reach (r : Route P n x y) : Reach P x y := by
  induction r with
  | here h => exact .base h
  | step h e _ ih => exact ((Reach.base h).step e ih.start).trans ih

theorem Route.later (r : Route P n x y) (le : n ≤ m) : Route P m x y := by
  induction r generalizing m with
  | here h => exact .here h
  | step h e _ ih =>
    cases m with
    | zero => omega
    | succ k => exact .step h e (ih (by omega))

theorem Route.mono (r : Route P n x y) (incl : ∀ z, P z → Q z) : Route Q n x y := by
  induction r with
  | here h => exact .here (incl _ h)
  | step h e _ ih => exact .step (incl _ h) e ih

theorem Route.translate (r : Route P n x y) (d : Site) (incl : ∀ z, P z → Q (shift z d)) :
    Route Q n (shift x d) (shift y d) := by
  induction r with
  | here h => exact .here (incl _ h)
  | step h e _ ih => exact .step (incl _ h) (adj_shift e _) ih

theorem route_exists (r : Reach P x y) : ∃ n : Nat, Route P n x y := by
  have t (w z) (q : Reach P w z) : ∃ n, Route P n z w := by
    induction q with
    | base h => exact ⟨0,.here h⟩
    | step _ e h ih =>
      obtain ⟨n,k⟩ := ih
      exact ⟨n+1,.step h e.symm k⟩
  exact t _ _ r.symm

theorem Finds.later (r : Finds P T n x) (le : n ≤ m) : Finds P T m x := by
  obtain ⟨y,path,hit⟩ := r
  exact ⟨y,path.later le,hit⟩

theorem Finds.reach (r : Finds P T n x) : ∃ y, Reach P x y ∧ T x y := by
  obtain ⟨y,path,hit⟩ := r
  exact ⟨y,path.reach,hit⟩

end Arena.Pinned

namespace Arena.Finite
open Arena.Pinned Arena.Point Arena.Slope

def routeTest (P : Region) (T : Site → Region) (n : Nat) (x : Site) : Bool :=
  growTest (fun _ => 3) (fun y => P y && T x y) P x n

variable {P : Region} {T : Site → Region} {x y z u : Site} {n : Nat}

theorem grow_route (P : Region) (t : Region) (n : Nat) (x : Site) :
    growCount (fun _ => 3) (fun y => P y && t y) P n x = 1 ↔
      ∃ y, Route (fun w => P w = true) n x y ∧ t y = true := by
  induction n generalizing x with
  | zero =>
    simp only [growCount]
    constructor
    · intro h
      have ok : (P x && t x) = true := by
        cases e : P x && t x <;> simp [e] at h ⊢
      simp only [Bool.and_eq_true] at ok
      exact ⟨x,.here ok.1,ok.2⟩
    · rintro ⟨y,path,ty⟩
      cases path with
      | here h => simp [h,ty]
  | succ n ih =>
    let F := growCount (fun _ => 3) (fun y => P y && t y) P n
    have small (y) : F y ≤ 1 := growCount_le ..
    have reach : (4:Int) ≤ 3+(incoming F x : Int) ↔ ∃ z, Adj x z ∧ F z = 1 := by
      have := small (E x)
      have := small (W x)
      have := small (N x)
      have := small (S x)
      unfold incoming
      constructor
      · intro paid
        by_cases f : F (E x) = 1
        · exact ⟨_,.inl rfl,f⟩
        by_cases g : F (W x) = 1
        · exact ⟨_,.inr (.inl rfl),g⟩
        by_cases h : F (N x) = 1
        · exact ⟨_,.inr (.inr (.inl rfl)),h⟩
        exact ⟨_,.inr (.inr (.inr rfl)),by omega⟩
      · rintro ⟨_,rfl|rfl|rfl|rfl,h⟩ <;> omega
    change (if F x = 1 ∨ P x = true ∧ (4:Int) ≤ 3+(incoming F x : Int) then 1 else 0) = 1 ↔ _
    have test (p : Prop) [Decidable p] : (if p then 1 else 0 : Nat) = 1 ↔ p := by
      by_cases h : p <;> simp [h]
    rw [test,reach]
    constructor
    · rintro (off|⟨px,z,e,ok⟩)
      · obtain ⟨y,r,h⟩ := (ih x).mp off
        exact ⟨y,r.later (by omega),h⟩
      · obtain ⟨y,r,h⟩ := (ih z).mp ok
        exact ⟨y,.step px e r,h⟩
    · rintro ⟨y,r,h⟩
      cases r with
      | here a => exact .inl ((ih x).mpr ⟨_,.here a,h⟩)
      | step a e w => exact .inr ⟨a,_,e,(ih _).mpr ⟨_,w,h⟩⟩

theorem routeTest_iff (P : Region) (T : Site → Region) (n : Nat) (x : Site) :
    routeTest P T n x = true ↔ Finds (fun w => P w = true) (fun w y => T w y = true) n x := by
  simp only [routeTest,growTest,decide_eq_true_eq,grow_route,Finds]

end Arena.Finite
