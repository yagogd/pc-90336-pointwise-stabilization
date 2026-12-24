import Arena.PointLabels

/-!
Binary closure from a set of seeds, allowing the update region to be
restricted. This specification quantifies over post-fixed complements.
The effective interface uses finite histories for individual membership.
-/
namespace Arena.Point

open Arena.Slope

def Grow (c : Signed) (A U : Site → Prop) (z : Site) : Prop :=
  ∀ P : Site → Prop, (∀ x, P x → ¬ A x) → (∀ x, P x → U x → SQuota c P x) → ¬ P z

variable {c d : Signed} {A B P Q U V : Site → Prop} {x y z i : Site}

theorem Grow.seed (hx : A x) : Grow c A U x :=
  fun _ avoid _ px => avoid x px hx

theorem Grow.out (hx : ¬ Grow c A U x) (ux : U x) :
    SQuota c (fun y => ¬ Grow c A U y) x := by
  unfold Grow at hx
  obtain ⟨P,no⟩ := Classical.not_forall.mp hx
  obtain ⟨avoid,no⟩ := Classical.not_forall.mp no
  obtain ⟨quota,no⟩ := Classical.not_forall.mp no
  exact (quota _ (Classical.byContradiction no) ux).mono
    (fun y _ py gy => gy P avoid quota py)

theorem Grow.start (hx : Grow c A U x) : A x ∨ U x := by
  by_cases a : A x
  · exact .inl a
  exact .inr (Classical.byContradiction (fun u =>
    hx (fun z => z = x) (by rintro _ rfl; exact a)
      (by rintro _ rfl k; exact False.elim (u k)) rfl))

theorem Grow.trans (hx : Grow c A U x) (seeds : ∀ z, A z → Grow d B V z)
    (action : ∀ z, U z → V z ∧ c z ≤ d z) : Grow d B V x := by
  intro P avoid quota
  apply hx
  · exact fun z pz az => seeds z az P avoid quota pz
  · intro z pz uz
    obtain ⟨vz,le⟩ := action z uz
    have := quota _ pz vz
    unfold SQuota at this ⊢
    omega

theorem Grow.mono (hx : Grow c A U x) (seeds : ∀ z, A z → B z)
    (action : ∀ z, U z → V z) : Grow c B V x :=
  hx.trans (fun z az => .seed (seeds z az)) (fun z uz => ⟨action z uz,Int.le_refl _⟩)

theorem SQuota.pull (h : SQuota d P (shift x i)) (le : c x ≤ d (shift x i)) :
    SQuota c (fun y => P (shift y i)) x := by
  have eq : off (fun y => P (shift y i)) = fun y => off P (shift y i) := rfl
  unfold SQuota at h ⊢
  rw [eq,shift_inc]
  omega

theorem Grow.move (hx : Grow c A U x) (i : Site)
    (seeds : ∀ z, A z → Grow d B V (shift z i))
    (action : ∀ z, U z → V (shift z i) ∧ c z ≤ d (shift z i)) :
    Grow d B V (shift x i) := by
  intro P avoid quota
  apply hx (fun z => P (shift z i))
  · exact fun z pz az => seeds z az P avoid quota pz
  · intro z pz uz
    obtain ⟨vz,le⟩ := action z uz
    exact (quota _ pz vz).pull le

/-- Cut a derivation at its first exits from a region. The set used for
the cut may be a single connected component of the reached sites. -/
theorem Grow.trim (hx : Grow c A U x) (rx : Q x)
    (bd : ∀ z, Q z → Grow c A U z → ¬ B z → ¬ A z ∧
      (U z → V z ∧ c z ≤ d z ∧ ∀ y, Adj z y → Grow c A U y → Q y)) :
    Grow d B V x := by
  intro P avoid quota px
  let R (z : Site) := ¬ Grow c A U z ∨ Q z ∧ P z
  apply hx R _ _ (.inr ⟨rx,px⟩)
  · intro z rz az
    have gz : Grow c A U z := .seed az
    obtain ⟨qz,pz⟩ := rz.resolve_left (fun h => h gz)
    exact (bd z qz gz (avoid z pz)).1 az
  · intro z rz uz
    by_cases gz : Grow c A U z
    · obtain ⟨qz,pz⟩ := rz.resolve_left (fun h => h gz)
      obtain ⟨vz,le,near⟩ := (bd z qz gz (avoid z pz)).2 uz
      have q := (quota _ pz vz).mono (Q:=R) (fun y e py => by
        by_cases gy : Grow c A U y
        · exact .inr ⟨near y e gy,py⟩
        · exact .inl gy)
      unfold SQuota at q ⊢
      omega
    · exact (Grow.out gz uz).mono (fun y _ hy => .inl hy)

theorem SQuota.whole (h : c x ≤ 3) : SQuota c (fun _ => True) x := by
  simpa [SQuota,incoming,off] using h

/-- If all rules above a cut need at least one active neighbour, each
reached site has a finite active path back to the cut. -/
theorem Grow.reaches (hx : Grow c A U x) (stop : Site → Prop)
    (base : ∀ z, A z → stop z) (stable : ∀ z, U z → ¬ stop z → c z ≤ 3) :
    ∃ z, stop z ∧ Reach (Grow c A U) z x := by
  apply Classical.byContradiction
  intro no
  let C := Reach (Grow c A U) x
  have root : C x := .base hx
  have dis (z : Site) (cz : C z) : ¬ stop z := fun k => no ⟨_,k,cz.symm⟩
  let P (z : Site) := ¬ Grow c A U z ∨ C z
  apply hx P _ _ (.inr root)
  · rintro z (h|h) az
    · exact h (.seed az)
    · exact dis z h (base z az)
  · rintro z (h|h) uz
    · exact (Grow.out h uz).mono (fun _ _ g => .inl g)
    · apply (SQuota.whole (stable z uz (dis z h))).mono
      intro y e _
      by_cases gy : Grow c A U y
      · exact .inr (h.step e gy)
      · exact .inl gy

end Arena.Point
