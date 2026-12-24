import Arena.Questions
import Arena.Torus

/-! The two-component recurrence of Questions records both chip heights
and toppling counts. It agrees at every time and site with the cumulative
clock, even on a nonperiodic, initially unstable configuration. -/
namespace Arena.Questions
open Torus

theorem fires_affordable (h : Grid) (x : Point) : 4 * fires h x ≤ h x := by
  unfold fires
  split <;> omega

theorem clock_tick (h : Grid) (t : Nat) (x : Point) :
    count h (t+1) x = count h t x + fires (state h t) x := by
  have bal := balance h t x
  rw [count]
  unfold step enabled fires
  split <;> split <;> omega

theorem height_tick (h : Grid) (t : Nat) (x : Point) :
    state h (t+1) x = after (state h t) x := by
  have old := balance h t x
  have now := balance h (t+1) x
  have paid := fires_affordable (state h t) x
  simp only [incoming,E,W,N,S] at old
  simp only [incoming,E,W,N,S,clock_tick h t] at now
  unfold after
  omega

theorem rounds_eq (h : Grid) (t : Nat) :
    rounds h t = (state h t, count h t) := by
  induction t with
  | zero =>
    apply Prod.ext
    · funext x
      simp only [rounds,state,incoming,count,Nat.add_zero,Nat.mul_zero,Nat.sub_zero]
    · rfl
  | succ t ih =>
    rw [rounds,ih]
    exact Prod.ext (funext fun x => (height_tick h t x).symm)
      (funext fun x => (clock_tick h t x).symm)

theorem infinite_iff (h : Grid) (x : Point) : infiniteAt h x ↔ InfiniteAt h x := by
  simp only [infiniteAt,rounds_eq,InfiniteAt]
  constructor
  · intro f k
    cases k with
    | zero => exact ⟨0,Nat.zero_le _⟩
    | succ k => exact f _ (Nat.succ_pos k)
  · exact fun f k _ => f k

theorem finite_iff (h : Grid) (x : Point) : finiteAt h x ↔ ¬ InfiniteAt h x := by
  simp only [finiteAt,rounds_eq,InfiniteAt]
  constructor
  · rintro ⟨B,hB⟩ inf
    obtain ⟨t,ht⟩ := inf (B+1)
    exact Nat.not_succ_le_self B (Nat.le_trans ht (hB t))
  · intro hf
    apply Classical.byContradiction
    intro hn
    apply hf
    intro k
    apply Classical.byContradiction
    intro hk
    exact hn ⟨k,fun t => Nat.le_of_not_ge (fun ge => hk ⟨t,ge⟩)⟩

/-- Absence of truncation in the subtraction follows from fires_affordable. -/
theorem physical_balance (h : Grid) (t : Nat) (x : Point) :
    let s := rounds h t
    s.1 x + 4 * s.2 x =
      h x + (s.2 (x.1+1,x.2) + s.2 (x.1-1,x.2) + s.2 (x.1,x.2+1) + s.2 (x.1,x.2-1)) := by
  rw [rounds_eq]
  exact balance h t x

end Arena.Questions
