import Arena.WorkWords
import Arena.FinitePins
import Arena.Torus

/-!
For a stable periodic background with finitely many deposits every round
has finite support. For an unstable periodic background an infinite set
of initially enabled sites already rules out finite total work.
-/

namespace Arena.Work
open Slope Torus

variable {a b : Field} {xs : List (Site × Nat)} {p q : Nat}

theorem finite_pc (fin : FiniteWork a) : ¬ InfiniteAt a O := by
  obtain ⟨v,hv,_⟩ := finite_iff_certificate.mp fin
  exact fun h => no_explosion_iff.mpr ⟨v,hv⟩ (propagates h)

theorem stable_of_finite (per : Axial b p q) (hp : 0 < p)
    (fin : FiniteWork (deposit b xs)) : Stable b := by
  obtain ⟨v,hv,R,hr⟩ := finite_iff_certificate.mp fin
  intro x
  let i : Int := (R : Int) + x.1.natAbs + 1
  let y : Site := (x.1 + i * (p:Int), x.2 + 0 * (q:Int))
  have far : R < radius y := by
    have := Int.mul_le_mul_of_nonneg_left (show (1:Int) ≤ p by omega)
      (show 0 ≤ i by unfold i; omega)
    rw [Int.mul_one] at this
    simp only [radius,y]
    unfold i at *
    omega
  have zero : v y = 0 := Nat.eq_zero_of_not_pos
    (fun pos => Nat.not_lt_of_ge (hr y pos) far)
  have bound := hv y
  have low := deposit_le b xs y
  have eq : b y = b x := per x i 0
  omega

theorem finite_round (hb : Stable b) (xs : List (Site × Nat)) (t : Nat) :
    Small (count (deposit b xs) t) := by
  induction t with
  | zero => exact ⟨0,by simp [count]⟩
  | succ t ih =>
    obtain ⟨R,hr⟩ := ih
    refine ⟨max (R+1) (Finite.sourceRadius xs),fun x hx => Nat.le_of_not_gt (fun far => ?_)⟩
    have zero (y) (e : Adj x y) : count (deposit b xs) t y = 0 := by
      have := radius_adj e.symm
      exact Nat.eq_zero_of_not_pos (fun h => by have := hr y h; omega)
    have self : count (deposit b xs) t x = 0 :=
      Nat.eq_zero_of_not_pos (fun h => by have := hr x h; omega)
    have a : x ∉ Finite.sources xs := by
      intro h
      have := Finite.sources_bound h
      omega
    have no : ¬ enabled (deposit b xs) (count (deposit b xs) t) x := by
      unfold enabled incoming
      rw [Finite.away a,zero (E x) (.inl rfl),zero (W x) (.inr (.inl rfl)),
        zero (N x) (.inr (.inr (.inl rfl))),zero (S x) (.inr (.inr (.inr rfl)))]
      have := hb x
      omega
    change 0 < count (deposit b xs) (t+1) x at hx
    rw [count,step,ite_eq_right no,self] at hx
    omega

/-- A common stopping time is equivalent to finite work only after
requiring stability of the unperturbed periodic table. -/
theorem finite_iff_time (per : Axial b p q) (hp : 0 < p) :
    FiniteWork (deposit b xs) ↔ Stable b ∧ ∃ t, Stable (state (deposit b xs) t) := by
  constructor
  · intro fin
    obtain ⟨w,hw,stable⟩ := longest fin
    refine ⟨stable_of_finite per hp fin,w.length,?_⟩
    have st : Stabilizer (deposit b xs) (visits w) := by
      intro x
      have := hw.balance x
      have := stable x
      omega
    have eq : count (deposit b xs) w.length = visits w :=
      funext (fun x => Nat.le_antisymm (least_action st _ x) (hw.le_count_length x))
    intro x
    unfold state
    rw [eq]
    have := st x
    omega
  · rintro ⟨hb,t,done⟩
    refine finite_of_certificate ⟨_,?_,finite_round hb xs t⟩
    intro x
    have := done x
    unfold state at this
    omega

end Arena.Work
