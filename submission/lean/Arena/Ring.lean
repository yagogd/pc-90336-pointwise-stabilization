import Arena.Pyramid
import Arena.Pins
namespace Arena

theorem finite_joint {b : Field} (hb : Stable b) (s : Site)
    (xs : List Site) (d : Field) (h : ∀ x ∈ xs, Reaches b s x (d x)) :
    ∃ v, Stabilizer b v ∧ ∀ x ∈ xs, v x + d x ≤ v s := by
  induction xs with
  | nil => exact ⟨_,stable_zero hb,fun _ e => by simp at e⟩
  | cons a xs ih =>
    obtain ⟨v,hv,va⟩ := h a (by simp)
    obtain ⟨u,hu,ux⟩ := ih (fun x hx => h _ (List.mem_cons.mpr (.inr hx)))
    obtain ⟨w,hw,hc⟩ := combine_drops hv hu s
    refine ⟨w,hw,?_⟩
    intro x hx
    have := hc x
    rcases List.mem_cons.mp hx with e|e
    · subst x; omega
    · have := ux x e; omega

/-- Uniform in the stabilizer: the exceptional point can be chosen before v. -/
theorem ring_uniform {b : Field} (hb : Stable b) :
    Explosive b ↔ ∃ M : Nat, ∀ r : Nat, 0 < r →
      ∃ x, Rim r x ∧ ∀ p : Field, Stabilizer b p → p O < p x + (r+1) + M := by
  constructor
  · intro he
    obtain ⟨M,hM⟩ := (ring_obstruction hb).mp he
    refine ⟨M,fun r hr => ?_⟩
    apply Classical.byContradiction
    intro hn
    let d : Field := fun x => if Box r x then 0 else (r+1)+M
    have h (x : Site) (hx : x ∈ fortSquare (r+1)) : Reaches b O x (d x) := by
      by_cases yes : Box r x
      · exact ⟨_,stable_zero hb,by simp [d,yes]⟩
      apply Classical.byContradiction
      intro hno
      apply hn
      refine ⟨x,⟨(mem_fortSquare ..).mp hx,yes⟩,fun p hp => ?_⟩
      have hh : ¬ p x + d x ≤ p O := fun e => hno ⟨p,hp,e⟩
      simp only [d,yes,↓reduceIte] at hh
      omega
    obtain ⟨v,hv,hall⟩ := finite_joint hb O _ d h
    obtain ⟨x,hx,bad⟩ := hM r hr v hv
    have le := hall x ((mem_fortSquare ..).mpr hx.1)
    simp only [d,hx.2,↓reduceIte] at le
    omega
  · rintro ⟨M,h⟩
    apply (ring_obstruction hb).mpr
    refine ⟨M,fun r hr p hp => ?_⟩
    obtain ⟨x,hx,low⟩ := h r hr
    exact ⟨x,hx,low _ hp⟩

/-- The factor 2 and the taxicab norm are fixed independently of the input.
No geometric radius bound, convexity or periodicity hypothesis occurs here. -/
theorem one_site_obstruction {b : Field} (hb : Stable b) :
    Explosive b ↔ ∃ x : Site, ¬ Reaches b O x (2*radius x) := by
  constructor
  · intro he
    obtain ⟨M,h⟩ := (ring_uniform hb).mp he
    obtain ⟨x,hx,low⟩ := h (M+1) (Nat.succ_pos M)
    refine ⟨x,?_⟩
    rintro ⟨v,hv,drop⟩
    have := low v hv
    unfold Rim Box at hx
    unfold radius at drop
    omega
  · rintro ⟨x,hx⟩
    apply Classical.byContradiction
    intro hn
    obtain ⟨v,c,hv,_,eq⟩ := (pyramid_iff hb).mpr hn (radius x)
    have h0 := eq O (by simp [Box,O])
    have he := eq x (by unfold Box radius; omega)
    have z : radius O = 0 := by decide
    simp only [pyramid,z] at h0 he
    exact hx ⟨v,hv,by omega⟩

theorem one_pin_criterion {b : Field} (hb : Stable b) :
    Explosive b ↔ ∃ x : Site, ∀ m : Nat, ∃ t : Nat,
      m < relax b (pin O m) t x + 2*radius x := by
  rw [one_site_obstruction hb]
  constructor
  · rintro ⟨x,h⟩
    refine ⟨x,fun m => ?_⟩
    apply Classical.byContradiction
    intro hn
    exact h ((reaches_iff_pin hb ..).mpr ⟨m,fun t => Nat.le_of_not_gt (fun e => hn ⟨t,e⟩)⟩)
  · rintro ⟨x,h⟩
    refine ⟨x,?_⟩
    intro hx
    obtain ⟨m,hm⟩ := (reaches_iff_pin hb ..).mp hx
    obtain ⟨t,ht⟩ := h m
    have := hm t
    omega
end Arena
