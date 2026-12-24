import Arena.PointGuardSplice

/-! Exterior realizability with a fixed exceptional disk. Approximants
may have different, arbitrarily large, radii of agreement at infinity.
This class is closed under finite maxima, so tangent sectors can be
handled independently, even when their transition bands overlap. -/
namespace Arena.Pinned
open Arena.Slope Arena.Point

def TailLocal (b : Field) (H : Signed) : Prop :=
  ∃ R : Nat, ∀ k : Nat, ∃ g : Signed,
    (∀ x, R < radius x → At b g x) ∧
    (∀ x, R < radius x → radius x ≤ k → g x = H x) ∧
    ∃ (F : Signed) (K : Nat), Local b F ∧ ∀ x, K < radius x → F x = g x

variable {b : Field} {H G f Q : Signed} {U : Site → Prop}
    {X Y : Site} {i m : Int}

theorem TailLocal.of_local (h : Local b H) : TailLocal b H :=
  ⟨0,fun _ => ⟨H,fun x _ => h.good x,fun _ _ _ => rfl,H,0,h,fun _ _ => rfl⟩⟩

theorem TailLocal.congr (h : TailLocal b H)
    (e : ∃ K : Nat, ∀ x, K < radius x → H x = G x) : TailLocal b G := by
  obtain ⟨R,h⟩ := h
  obtain ⟨K,e⟩ := e
  refine ⟨R+K,fun k => ?_⟩
  obtain ⟨g,good,fit,last⟩ := h k
  exact ⟨g,fun x hx => good x (by omega),
    fun x hx le => (fit x (by omega) le).trans (e x (by omega)),last⟩

theorem TailLocal.join (h : TailLocal b H) (g : TailLocal b G) :
    TailLocal b (fun x => max (H x) (G x)) := by
  obtain ⟨R,h⟩ := h
  obtain ⟨S,g⟩ := g
  refine ⟨R+S,fun k => ?_⟩
  obtain ⟨u,hu,eu,F,A,hF,eF⟩ := h k
  obtain ⟨v,hv,ev,T,B,hT,eT⟩ := g k
  refine ⟨fun x => max (u x) (v x),?_,?_,_,A+B,hF.join hT,?_⟩
  · intro x hx
    by_cases le : v x ≤ u x
    · exact (hu x (by omega)).lift (Int.max_eq_left le) (fun _ _ => Int.le_max_left ..)
    · exact (hv x (by omega)).lift (Int.max_eq_right (by omega)) (fun _ _ => Int.le_max_right ..)
  · intro x hx le
    dsimp only
    rw [eu x (by omega) le,ev x (by omega) le]
  · intro x hx
    rw [eF x (by omega),eT x (by omega)]

theorem TailLocal.pays (h : TailLocal b H) :
    ∃ K : Nat, ∀ x, K < radius x → At b H x := by
  obtain ⟨R,h⟩ := h
  refine ⟨R+1,fun x hx => ?_⟩
  obtain ⟨g,good,fit,_⟩ := h (radius x+1)
  apply (good x (by omega)).lift (fit x (by omega) (by omega)).symm
  intro y e
  have := radius_adj e
  have := radius_adj e.symm
  exact Int.le_of_eq (fit y (by omega) (by omega))

theorem TailLocal.recover (h : TailLocal b H) (ok : Good b H) : Local b H := by
  obtain ⟨R,h⟩ := h
  apply local_closure
  intro r
  let K := R+r+1
  obtain ⟨g,good,fit,F,A,hF,eF⟩ := h (K+1)
  let W (x) := if radius x ≤ K then H x else g x
  have small (x) (hx : radius x ≤ K+1) : W x = H x := by
    unfold W
    split
    · rfl
    next e => exact fit _ (by unfold K at *; omega) hx
  have far (x) (hx : K ≤ radius x) : W x = g x := by
    unfold W
    split
    next e => exact (fit x (by unfold K at *; omega) (by omega)).symm
    · rfl
  have pay : Good b W := by
    intro x
    by_cases le : radius x ≤ K
    · exact (ok x).lift (small x (by omega))
        (fun _ e => Int.le_of_eq (small _ (by have := radius_adj e; omega)).symm)
    · exact (good x (by unfold K at *; omega)).lift (far x (by omega))
        (fun _ e => Int.le_of_eq (far _ (by have := radius_adj e.symm; omega)).symm)
  exact ⟨W,hF.modify pay ⟨A+K,fun x hx => (eF x (by omega)).trans (far x (by omega)).symm⟩,
    fun x hx => small x (by unfold K; omega)⟩

theorem FinitePeak.tail [DecidablePred U] (peak : FinitePeak b f X Y)
    (real : Local b H)
    (fit : ∃ J : Nat, ∀ x, J < radius x → U x →
      i ≤ depth X Y x ∧ f x + m ≤ H x ∧
      ∀ y, Adj x y → ¬ U y → f y + (m+1) ≤ H y) :
    TailLocal b (fun x => if U x then max (H x) (f x + (m+1)) else H x) := by
  obtain ⟨J,fit⟩ := fit
  refine ⟨J,fun r => ?_⟩
  obtain ⟨h,K,good,same,cut⟩ := peak (i-radius X-radius Y) (m+1) r
  let G (x) := if U x then max (H x) (h x) else H x
  refine ⟨G,?_,?_,H,J+K,real,?_⟩
  · intro x hx
    by_cases inside : U x
    · obtain ⟨floors,_,edge⟩ := fit x hx inside
      apply (real.good.join good x).lift (ite_eq_left inside)
      intro y e
      by_cases iy : U y
      · exact Int.le_of_eq (ite_eq_left iy).symm
      · have top := edge y e iy
        have cap := (cut y (by
          have := projection_step X e.symm
          have := projection_step Y e.symm
          unfold depth at *; omega)).1
        unfold G
        rw [ite_eq_right iy]
        omega
    · exact (real.good x).lift (ite_eq_right inside)
        (fun _ _ => by unfold G; split <;> omega)
  · intro x _ hx
    unfold G
    rw [same x hx]
  · intro x hx
    unfold G
    split
    next inside =>
      obtain ⟨floors,low,_⟩ := fit x (by omega) inside
      obtain ⟨cap,contact⟩ := cut x (by omega)
      exact (Int.max_eq_left (show h x ≤ H x from Int.le_of_not_gt (fun e =>
        Nat.not_le_of_lt (by omega) (contact (by omega))))).symm
    · rfl

#print axioms TailLocal.recover
#print axioms FinitePeak.tail
end Arena.Pinned
