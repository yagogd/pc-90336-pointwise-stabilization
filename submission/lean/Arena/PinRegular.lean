import Arena.TiltCylinder
import Arena.Regularization

/-! A finite-cylinder Lipschitz bound may be certified by testing just
regularized fields. With penalty D+1, an improving translation cannot
realize the envelope as soon as the envelope itself has slope at most D.
The argument does not assume any global effective gradient bound. -/

namespace Arena.Slope

variable {b v w : Field} {h : Signed} {t : Site} {p q D K : Nat}

theorem cyl_slope (bd : CylGradient b t D) (ph : Physical b h) (cy : Cyl t h) :
    SlopeBound h D := by
  intro x y he
  have := bd _ ph.hold cy.hold x y he
  dsimp only at this
  omega

theorem regular_cylinder (env : Envelope b v K w) (cv : Period v t) : Period w t := by
  have eq (x z : Site) : v (shift (shift x t) z) = v (shift x z) := by
    rw [shift_assoc,shift_comm t z,← shift_assoc,cv]
  intro x
  obtain ⟨z,hz,e⟩ := env.1 x
  obtain ⟨d,hd,a⟩ := env.1 (shift x t)
  have := env.2 (shift x t) z hz
  rw [eq] at this a
  have := env.2 x d hd
  omega

theorem exact_envelope (env : Envelope b v (D+1) w)
    (sl : SlopeBound (fun z => -(w z : Int)) D) : w = v := by
  funext x
  obtain ⟨z,_,e⟩ := env.1 x
  have := sl.drift x z
  have := env.le (shift x z)
  rw [Nat.add_mul,Nat.one_mul] at e
  have ne : radius z = 0 := by omega
  have oz : z = O := by unfold radius at ne; exact Prod.ext (by simp [O]; omega) (by simp [O]; omega)
  simpa [oz,shift_O,O,radius,shift] using e

theorem cylinder_of_regular (hp : 0 < p) (hq : 0 < q) (per : Axial b p q)
    (check : ∀ g, Physical b g → Cyl t g → SlopeBound g (regularGradient p q (D+1)) →
      SlopeBound g D) : CylGradient b t D := by
  intro h hh cy
  obtain ⟨v,A,hv,eq⟩ := hh.1.stabilizer
  have cv : Period v t := by
    intro x; have := eq x; have e := eq (shift x t); rw [cy] at e; omega
  obtain ⟨w,env⟩ := exists_envelope b v (D+1)
  have hw := env.stabilizes hv
  have cw := regular_cylinder env cv
  have reg := env.regular.lipschitz hp hq per hw
  have sl : SlopeBound (fun z => -(w z : Int)) D := by
    apply check
    · simpa only [Int.zero_sub] using of_stabilizer hw 0
    · intro x; dsimp only; rw [cw]
    · intro x y e; have := reg x y e; dsimp only; omega
  have same := exact_envelope env sl
  subst w
  intro x y e
  have := sl x y e; dsimp only at this; have := eq x; have := eq y; omega

#print axioms cylinder_of_regular
end Arena.Slope
