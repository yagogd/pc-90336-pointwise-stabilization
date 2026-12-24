import Arena.PointGuard

/-!
Glue a corner over any locally realizable guard. The exterior comparison
is needed only along outward edges. Inside a finite exceptional disk
the resulting field need only satisfy the original inequalities.
-/
namespace Arena.Pinned

open Arena.Slope Arena.Point

variable {b c a : Field} {xs : List (Site × Nat)} {H g h f Q : Signed}
  {p q D J R B : Nat} {X Y z v : Site} {i j A k m : Int} {U : Site → Prop}

theorem FinitePeak.splice [DecidablePred U] (peak : FinitePeak b f X Y)
    (real : Local b H) (pay : Good b Q)
    (floors : ∀ x, U x → A ≤ depth X Y x)
    (fit : ∃ J : Nat, ∀ x, J < radius x →
      Q x = (if U x then max (H x) (f x + (m+1)) else H x) ∧
      (U x → f x + m ≤ H x) ∧
      (U x → ∀ y, Adj x y → ¬ U y → f y + (m+1) ≤ H y)) : Local b Q := by
  obtain ⟨J,fit⟩ := fit
  apply local_closure
  intro r
  let R := J+r+1
  obtain ⟨h,K,good,same,cut⟩ := peak (A-radius X-radius Y) (m+1) (R+1)
  let G (x) := if U x then max (H x) (h x) else H x
  let W (x) := if radius x ≤ R then Q x else G x
  have near (x) (hx : radius x ≤ R) : W x = Q x := ite_eq_left hx
  have far (x) (hx : R ≤ radius x) : W x = G x := by
    unfold W
    split
    next e =>
      rw [(fit _ (by unfold R at hx; omega)).1]
      unfold G
      rw [same _ (by omega)]
    · rfl
  have gr : ∀ x, H x ≤ G x := by intro x; unfold G; split <;> omega
  have ok : Good b W := by
    intro x
    by_cases small : radius x < R
    · exact (pay x).lift (near x (by omega))
        (fun y e => Int.le_of_eq (near _ (by have := radius_adj e; omega)).symm)
    have use : At b G x := by
      by_cases inside : U x
      · apply (real.good.join good x).lift (ite_eq_left inside)
        intro y e
        by_cases iy : U y
        · exact Int.le_of_eq (ite_eq_left iy).symm
        · have top := (fit x (by unfold R at small; omega)).2.2 inside y e iy
          have cap := (cut y (by
            have := floors x inside
            have := projection_step X e.symm
            have := projection_step Y e.symm
            unfold depth at *; omega)).1
          unfold G
          rw [ite_eq_right iy]
          omega
      · exact (real.good x).lift (ite_eq_right inside) (fun _ _ => gr _)
    by_cases eq : radius x = R
    · have shell : W x = Q x := near _ (by omega)
      exact (pay x).lift shell (by
        intro y e
        have := radius_adj e
        by_cases sm : radius y ≤ R
        · exact Int.le_of_eq (near _ sm).symm
        · rw [far y (by omega),(fit y (by unfold R at sm; omega)).1]
          unfold G
          rw [same _ (by omega)]
          exact Int.le_refl _)
    exact use.lift (far _ (by omega))
      (fun y e => Int.le_of_eq (far _ (by have := radius_adj e.symm; omega)).symm)
  refine ⟨W,real.modify ok ⟨R+K,fun x hx => ?_⟩,fun x hx => near _ (by unfold R; omega)⟩
  rw [far _ (by omega)]
  unfold G
  split
  next inside =>
    have low := (fit _ (by unfold R at hx; omega)).2.1 inside
    obtain ⟨cap,contact⟩ := cut x (by have := floors x inside; omega)
    exact (Int.max_eq_left (show h x ≤ H x from Int.le_of_not_gt (fun e =>
      Nat.not_le_of_lt (by omega) (contact (by omega))))).symm
  · rfl

#print axioms FinitePeak.splice

end Arena.Pinned
