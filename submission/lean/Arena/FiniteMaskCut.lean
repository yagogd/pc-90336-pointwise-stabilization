import Arena.FiniteMaskPump

/-! Local verification of shortening one tube. Both endpoints of each
severed edge are checked, since the interior and exterior quotas both
have to survive. On the long sides the mask is forced. -/

namespace Arena.Finite.Mask

open Point Alt Slope

def width (ns ms : List Site) (r : Nat) := lineWidth (size ns ms) r

def enter (ns ms : List Site) (D r : Nat) := floorCut (size ns ms) (width ns ms r) (depth D r)

structure Cut (ns ms : List Site) (p q D r : Nat) (T : Site → Prop)
    (n X : Site) (t : Int) (k : Nat) : Prop where
  axis : Axis (size ns ms) n X
  low : enter ns ms D r ≤ t
  pos : 0 < k
  div : p*q ∣ k
  seam : Matches T n X (size ns ms) (width ns ms r) t (times k X)

variable {ns ms : List Site} {p q D r k : Nat} {n X x y : Site} {t : Int}
  {c : Signed} {A B : Region} {T : Site → Prop}

theorem Cut.positive (g : Cut ns ms p q D r T n X t k) : 0 < t := by
  have := g.low
  unfold enter floorCut limit at this
  omega

theorem Cut.near (g : Cut ns ms p q D r T n X t k)
    (hx : Tube n X (width ns ms r) t x) :
    Tube n X (width ns ms r + size ns ms) (limit (size ns ms) (width ns ms r) (depth D r)) x := by
  have low := g.low
  unfold enter floorCut at low
  obtain ⟨hn,ht⟩ := hx
  exact ⟨by omega,by omega⟩

theorem Cut.sync (g : Cut ns ms p q D r T n X t k)
    (hx : Tube n X (width ns ms r) t x) :
    Same (basis ns ms) p q (depth D r) x (shift x (times k X)) :=
  g.axis.sync (g.near hx) g.div

theorem Cut.transfer (g : Cut ns ms p q D r T n X t k) {α : Type} {f : Site → α}
    (hu : Uniform ns p q D f) (hx : Tube n X (width ns ms r) t x) :
    f x = f (shift x (times k X)) :=
  hu _ _ ((g.sync hx).weaken basis_left (by unfold depth; omega))

theorem Cut.further (g : Cut ns ms p q D r T n X t k)
    (hx : Tube n X (width ns ms r) t x) :
    energy x < energy (shift x (times k X)) :=
  growth (Int.lt_of_lt_of_le g.positive hx.2) g.pos

theorem Cut.border (g : Cut ns ms p q D r T n X t k) (hb : Uniform ns p q D B)
    (h : Fit c A B ms r T)
    (near : Tube n X (width ns ms r + size ns ms)
      (limit (size ns ms) (width ns ms r) (depth D r)) x)
    (edge : (projection X x-t).natAbs ≤ size ns ms ∨
      size ns ms * r < (projection n x).natAbs) : T x ↔ T (shift x (times k X)) := by
  rcases edge with top|side
  · exact g.seam x near.1 top
  · have eq := g.axis.sync near g.div
    have clear := g.axis.clear near side
    have clear' := mt (same_exceptions eq (r:=r) (by unfold depth; omega)).mpr clear
    rw [h.fixed _ clear,h.fixed _ clear',hb _ _ (eq.weaken basis_left (by unfold depth; omega))]

theorem Cut.across (g : Cut ns ms p q D r T n X t k) (hb : Uniform ns p q D B)
    (h : Fit c A B ms r T) (e : Adj x y)
    (hx : Tube n X (width ns ms r) t x) (hy : ¬ Tube n X (width ns ms r) t y) :
    (T x ↔ T (shift x (times k X))) ∧ (T y ↔ T (shift y (times k X))) := by
  have a := projection_step X e
  have b := projection_step X e.symm
  have c₁ := projection_step n e
  have c₂ := projection_step n e.symm
  have bx := g.axis.bx
  have bn := g.axis.bn
  have lo := g.low
  unfold enter floorCut at lo
  have close := g.near hx
  unfold Tube at hx hy
  have near : Tube n X (width ns ms r + size ns ms)
      (limit (size ns ms) (width ns ms r) (depth D r)) y := ⟨by omega,by omega⟩
  refine ⟨g.border hb h close ?_,g.border hb h near ?_⟩ <;>
    unfold width lineWidth at hx hy <;> omega

theorem Cut.splice (g : Cut ns ms p q D r T n X t k) (dat : Data ns p q D c A B)
    (h : Fit c A B ms r T) :
    ∃ U, Fit c A B ms r U ∧
      (∀ x, Tube n X (width ns ms r) t x → (U x ↔ T (shift x (times k X)))) ∧
      (∀ x, ¬ Tube n X (width ns ms r) t x → (U x ↔ T x)) := by
  classical
  let U := fun x => if Tube n X (width ns ms r) t x then T (shift x (times k X)) else T x
  have ins (x) (hx : Tube n X (width ns ms r) t x) : U x ↔ T (shift x (times k X)) :=
    Iff.of_eq (ite_eq_left hx)
  have out (x) (hx : ¬ Tube n X (width ns ms r) t x) : U x ↔ T x :=
    Iff.of_eq (ite_eq_right hx)
  refine ⟨U,⟨?_,?_,?_⟩,ins,out⟩
  · intro x ux
    by_cases hx : Tube n X (width ns ms r) t x
    · obtain ⟨avoid,quota⟩ := h.localTest _ ((ins _ hx).mp ux)
      refine ⟨by rwa [g.transfer dat.ha hx],?_⟩
      apply (quota.pull (Int.le_of_eq (g.transfer dat.hc hx))).mono
      intro y e hy
      by_cases inside : Tube n X (width ns ms r) t y
      · exact (ins _ inside).mpr hy
      · exact (out _ inside).mpr ((g.across dat.hb h e hx inside).2.mpr hy)
    · obtain ⟨avoid,quota⟩ := h.localTest _ ((out _ hx).mp ux)
      refine ⟨avoid,quota.mono ?_⟩
      intro y e hy
      by_cases inside : Tube n X (width ns ms r) t y
      · exact (ins _ inside).mpr ((g.across dat.hb h e.symm inside hx).1.mp hy)
      · exact (out _ inside).mpr hy
  · intro x fixed
    by_cases hx : Tube n X (width ns ms r) t x
    · have fixed' := mt (same_exceptions (g.sync hx) (r:=r) (by unfold depth; omega)).mpr fixed
      rw [ins _ hx,h.fixed _ fixed',g.transfer dat.hb hx]
    · exact (out _ hx).trans (h.fixed _ fixed)
  · obtain ⟨R,far⟩ := h.far
    refine ⟨R,fun x big => ?_⟩
    have large := Nat.lt_of_lt_of_le big (radius_energy x)
    by_cases hx : Tube n X (width ns ms r) t x
    · rw [ins _ hx,far _ (Nat.lt_trans large (g.further hx)),g.transfer dat.hb hx]
    · exact (out _ hx).trans (far _ large)

end Arena.Finite.Mask
