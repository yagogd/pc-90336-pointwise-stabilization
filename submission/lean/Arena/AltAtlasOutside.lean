import Arena.AltAtlasConstant
import Arena.FinitePolar

/-! A complete front gives a vanishing tail for any finite obstacle.
In each layer move the new front past the previous support and its collar. -/
namespace Arena.Alt
open Arena.Point

variable {b g u : Field} {n z : Site} {p q K : Nat} {S : List Site}

private theorem lower_period (hz : Period b z) (hn : projection n z < 0) (t : Int) :
    ∃ d, Period b d ∧ projection n d < t := by
  have move (k : Nat) : ∃ d, Period b d ∧ projection n d ≤ -(k:Int) := by
    induction k with
    | zero => exact ⟨O,period_zero _,by simp [O,projection]⟩
    | succ k ih =>
      obtain ⟨d,h,l⟩ := ih
      exact ⟨shift d z,h.plus hz,by rw [projection_shift]; omega⟩
  obtain ⟨d,h,l⟩ := move (1-t).toNat
  exact ⟨d,h,by omega⟩

theorem front_stack (hp : 0 < p) (hq : 0 < q) (per : Axial b p q) (hb : Stable b)
    (ne : n ≠ O) (front : FullFront b n) (L : Int) (K : Nat) :
    ∃ (v : Field) (M : Int), Stabilizer b v ∧ (∀ x, projection n x ≤ L → v x = K) ∧
      ∀ x, M ≤ projection n x → v x = 0 := by
  obtain ⟨F,lo,hi,fort,low,full⟩ := front
  obtain ⟨z,hz,hn⟩ := negativePeriod per hp hq ne
  induction K with
  | zero => exact ⟨fun _ => 0,0,stable_zero hb,fun _ _ => rfl,fun _ _ => rfl⟩
  | succ k ih =>
    obtain ⟨u,M,stab,left,right⟩ := ih
    obtain ⟨d,pd,small⟩ := lower_period hz hn (lo - max L M - radius n)
    let w (x : Site) := outside F (shift x d)
    have one (x : Site) : w x ≤ 1 := by unfold w outside; split <;> omega
    refine ⟨fun x => u x + w x,max M (hi-projection n d),?_,?_,?_⟩
    · intro x
      have sum : incoming (fun x => u x + w x) x = incoming u x + incoming w x := by
        simp only [incoming]
        omega
      rw [sum]
      dsimp only
      by_cases inside : F (shift x d) = true
      · have ge := low _ inside
        rw [projection_shift] at ge
        have empty (y : Site) (a : Adj x y) : u y = 0 :=
          right _ (by have := projection_step n a.symm; omega)
        have eq : incoming w x = incoming (outside F) (shift x d) := shift_inc _ _ _
        have quota := fort.2 _ inside
        rw [pd x] at quota
        rw [eq,incoming,empty _ (.inl rfl),empty _ (.inr (.inl rfl)),
          empty _ (.inr (.inr (.inl rfl))),empty _ (.inr (.inr (.inr rfl)))]
        omega
      · have val : w x = 1 := by simp [w,outside,inside]
        have := stab x
        have cmp := incoming_mono (v := fun _ => 1) one x
        change incoming w x ≤ 4 at cmp
        rw [val]
        omega
    · intro x hx
      have out : F (shift x d) ≠ true := by
        intro h
        have := low _ h
        rw [projection_shift] at this
        omega
      simp [left x hx,w,outside,out]
    · intro x hx
      simp [right x (by omega),w,outside,full (shift x d) (by rw [projection_shift]; omega)]

theorem zero_outside (hp : 0 < p) (hq : 0 < q) (per : Axial b p q) (hb : Stable b)
    (hu : LeastMajorant b g u) (bound : ∀ x, u x ≤ K) (support : ∀ x, g x ≠ 0 → x ∈ S)
    (front : FullFront b n) : ∃ D : Nat, ∀ x, D ≤ projection n x → u x = 0 := by
  by_cases ne : n = O
  · exact ⟨1,fun x h => by simp [ne,O,projection] at h⟩
  obtain ⟨B,hB⟩ := bound_list (fun x => (projection n x).natAbs) S
  obtain ⟨v,M,hv,left,right⟩ := front_stack hp hq per hb ne front B K
  have ge (x : Site) : g x ≤ v x := by
    by_cases h : g x = 0
    · omega
    have := hB x (support _ h)
    rw [left x (by omega)]
    exact Nat.le_trans (hu.1.2 x) (bound x)
  refine ⟨M.toNat,?_⟩
  intro x hx
  have := hu.2 v ⟨hv,ge⟩ x
  rw [right x (by omega)] at this
  omega

end Arena.Alt
