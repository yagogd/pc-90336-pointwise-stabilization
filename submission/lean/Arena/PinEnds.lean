import Arena.PinPull
import Arena.PointFacet

/-! Simultaneous high contacts at a nonzero vertex. The maximum is
taken for the full envelope. A different physical field witnessing each
individual contact is all that the two cylinder tests need. -/
namespace Arena.Pinned
open Arena.Slope Arena.Point

variable {b c a : Field} {xs : List (Site × Nat)} {H g h f : Signed}
  {p q D J r : Nat} {X Y x y z u : Site} {i j A k m K L U : Int} {P Q : Site → Prop}
  {dx dy : Bool}

theorem pinpoint (env : Finite.PinnedEnvelope b (Finite.sources xs) a H) (z : Site) :
    ∃ h, Physical b h ∧ (∀ x, h x ≤ H x) ∧ h z = H z := by
  obtain ⟨h,hh,eq⟩ := env.localize (Finite.sourceRadius xs + radius z)
  refine ⟨h,hh,env.major _ hh ?_,eq z (by omega)⟩
  intro x hx
  rw [eq x (Nat.le_trans (Finite.sources_bound hx) (Nat.le_add_right ..))]
  exact env.ceiling x hx

theorem upper_arm (env : Finite.PinnedEnvelope b (Finite.sources xs) a H)
    (peak : Peak H f m X Y) (hd : GradientBound b D) (sf : SlopeBound f J)
    (phase : PhaseData b c p q f) (det : determinant X Y ≠ 0)
    (polar : Polar c u) (block : ¬ReverseOffer c p q X Y dx)
    (tx : AxisTest b f (Cone X Y) X Y u D dx)
    (ty : AxisTest b f (Cone X Y) Y X u D dy) :
    Ends c H f m X Y := by
  obtain ⟨t,xt⟩ := tx.control (cone_nested X Y) polar
  obtain ⟨w,yt⟩ := ty.control (cone_nested X Y) polar
  obtain ⟨R,hr⟩ := peak.2
  let r := R.toNat
  let d := t+w+radius X+radius Y
  let K := (r:Int)+d
  let C (h : Signed) (x : Site) := Cone X Y r x ∧ h x - f x = m
  have axes (h : Signed) (hh : Physical b h) (le : ∀ x, h x ≤ H x) :
      Point.Axis c (C h) X Y dx K ∧ Point.Axis c (C h) Y X dy K := by
    let h' := fun x => h x + -h O
    have held : Held b h' := ⟨hh.plus _,by unfold h'; omega⟩
    have top : Ceiling (Cone X Y) f h' r (m-h O) := by
      intro x hx
      have := hr x (by unfold depth; unfold Cone r at hx; omega)
      have := le x
      unfold h'
      omega
    have ce : Point.Contact (Cone X Y) f h' r (m-h O) = C h := by
      funext x; apply propext
      simp only [Point.Contact,C,h',and_congr_right_iff]
      intro _
      omega
    have xa := xt d (by unfold d; omega) _ held (held.1.local.slope hd) _ _ top
    have ya := yt d (by unfold d; omega) _ held (held.1.local.slope hd) _ _ top
    rw [ce] at xa ya
    exact ⟨xa,ya⟩
  intro i
  by_cases wall : FullFront c X
  · refine ⟨K,.inr wall,?_⟩
    intro A
    refine ⟨max K A + armBudget p q Y,fun z hit hz => ?_⟩
    unfold depth at hz
    obtain ⟨h,hh,le,atZ⟩ := pinpoint env z
    obtain ⟨xa,ya⟩ := axes h hh le
    have quota : InnerQuota c (C h) X Y r :=
      phase.corner_quota hh.1
        (fun x hx => Int.le_trans (Int.sub_le_sub_right (le x) _)
          (hr x (by unfold depth; unfold Cone r at hx; omega)))
    have root : C h z := ⟨by unfold Cone; unfold K at hz; omega,by rw [atZ]; exact hit⟩
    obtain ⟨s,path,cut⟩ := contact_arm (d:=d) phase.stable phase.per phase.hp phase.hq
      (det_nz det) block xa ya quota (by unfold d; omega) root (by unfold K at hz; omega)
    refine ⟨s,path.mono ?_,cut⟩
    intro v hv
    have := le v
    have := hv.1.2
    have := hv.2
    exact ⟨by unfold Crest; omega,by omega⟩
  · refine ⟨i,.inl rfl,?_⟩
    intro A
    obtain ⟨B,hB⟩ := trap_ceiling phase (recurrent_of_no_offer phase.per phase.hp phase.hq block)
      env.localize.good det (env.localize.slope hd) sf peak wall i A
    let L := max B (max A K)
    refine ⟨L + armBudget p q Y,fun z hit hz => ?_⟩
    obtain ⟨h,hh,le,atZ⟩ := pinpoint env z
    obtain ⟨xa,ya⟩ := axes h hh le
    apply pull_outer (L:=L) phase (det_nz det) wall block xa ya
      (by unfold L; omega) _ hh.1 le (by rw [atZ]; exact hit)
      (by unfold depth at hz; omega) (by unfold L; omega)
      (fun x trap high => hB x trap (by unfold L at high; omega))
    intro x hy hx eq
    exact ⟨by unfold Cone; unfold L K at *; omega,eq⟩

theorem protect_corner (env : Finite.PinnedEnvelope b (Finite.sources xs) a H)
    (peak : Peak H f m X Y) (phase : PhaseData b c p q f)
    (det : determinant X Y ≠ 0) (inside : Inside H f m X Y i j)
    (lower : ∃ z, ∀ x, z ≤ H x - f x)
    (ne : u ≠ O) (nx : 0 ≤ projection X u) (ny : 0 ≤ projection Y u)
    (polar : Polar c u) (one : Ends c H f m X Y) (two : Ends c H f m Y X) :
    Fixed H f m X Y := by
  obtain ⟨k,hk,h⟩ := one i
  obtain ⟨t,ht,g⟩ := two j
  have arcs := extend_arcs h g peak
  rcases hk with rfl|a
  · rcases ht with rfl|d
    · exact protect_plain env phase.good det inside peak arcs
    · exact (protect_wall env phase (det_swap det) inside.swap peak.swap d arcs.swap lower).swap
  · rcases ht with rfl|d
    · exact protect_wall env phase det inside peak a arcs lower
    · have xx : projection X u = 0 := by
        have := Int.le_of_not_gt (fun e => polar X e a)
        omega
      have yy : projection Y u = 0 := by
        have := Int.le_of_not_gt (fun e => polar Y e d)
        omega
      apply False.elim
      apply ne
      apply dot_pair_injective det
      · rw [dot_symm u,dot_symm O,dot_zero]; exact xx
      · rw [dot_symm u,dot_symm O,dot_zero]; exact yy

end Arena.Pinned
