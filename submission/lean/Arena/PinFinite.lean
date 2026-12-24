import Arena.PinBurn
import Arena.TiltMax

/-! If only finitely many mandatory sites can be eliminated, the
independent support sets for the outstanding inequalities can be
combined. Their union has finitely many additions. -/

namespace Arena.Exterior
open Arena.Point Arena.Slope

def ValidTail (c : Signed) (B : Set) : Prop :=
  ∃ R : Nat, ∀ x, R < radius x → B x → SQuota c B x

def Bounded (F : Set) : Prop := ∃ R : Nat, ∀ x, F x → radius x ≤ R

def Backing (c : Signed) (A B E : Set) (r : Nat) (T : Set) : Prop :=
  (∀ y, T y → ¬ A y ∧ (B y ∨ E y) ∧ ¬ Burn c A B E y) ∧
  (∀ y, T y → ¬ B y → SQuota c T y) ∧
  ∀ y, T y → ¬ B y → radius y ≤ r

variable {c : Signed} {A B E T F : Set} {P Q L : List Site} {x y : Site}

theorem Bounded.list (h : Bounded F) : ∃ P : List Site, ∀ z, z ∈ P ↔ F z := by
  classical
  obtain ⟨R,hR⟩ := h
  refine ⟨(fortSquare R).filter (fun z => decide (F z)),fun z => ?_⟩
  rw [List.mem_filter,decide_eq_true_eq]
  exact ⟨fun e => e.2,fun e => ⟨(mem_fortSquare ..).mpr (by
    have := hR z e; unfold radius at this; omega),e⟩⟩

theorem Burn.can_pay (small : Bounded (Burn c A B E)) (bx : B x) (no : ¬ Burn c A B E x) :
    ∃ r : Nat, ∀ R ≥ r, ∃ U, Backing c A B E R U ∧ U x ∧ SQuota c U x := by
  obtain ⟨P,hP⟩ := small.list
  obtain ⟨U,ux,h,free,quota⟩ := Burn.out (fun z ez => (hP z).mp ez) bx no
  obtain ⟨r,hr⟩ := h.2
  refine ⟨r,fun R big => ⟨U,⟨?_,fun z hz e => quota z hz (.inr e),?_⟩,ux,
    quota x ux (.inl rfl)⟩⟩
  · intro y hy
    exact ⟨(h.1 _ hy).1,(h.1 _ hy).2,fun e => free y hy ((hP y).mpr e)⟩
  · exact fun y hy e => Nat.le_trans (Nat.le_of_not_gt (fun gt => e (hr y gt hy))) big

theorem Burn.make (tail : ValidTail c B) (large : ¬ Bounded B)
    (small : Bounded (Burn c A B E)) : Change c A B E := by
  obtain ⟨K,hK⟩ := tail
  obtain ⟨L,hL⟩ := show Bounded (Burn c A B E) from small
  let alive (x : Site) := B x ∧ ¬ Burn c A B E x
  let ready (x : Site) (r : Nat) :=
    alive x → ∃ U, Backing c A B E r U ∧ U x ∧ SQuota c U x
  have one (x : Site) : ∃ r, ∀ R ≥ r, ready x R := by
    by_cases h : alive x
    · obtain ⟨r,hr⟩ := can_pay small h.1 h.2
      exact ⟨r,fun R e _ => hr R e⟩
    · exact ⟨0,fun _ _ g => False.elim (h g)⟩
  obtain ⟨r,hr⟩ := finite_sync_ball ready one (K+L+1)
  let T (x : Site) := alive x ∨ ∃ U, Backing c A B E r U ∧ U x
  have sub (U : Set) (hU : Backing c A B E r U) (x : Site) (hx : U x) : T x :=
    .inr ⟨U,hU,hx⟩
  have dead (x : Site) (tx : T x) (bx : B x) : alive x := by
    rcases tx with hx|⟨U,hU,ux⟩
    · exact hx
    · exact ⟨bx,(hU.1 x ux).2.2⟩
  have outside (x : Site) (hx : r < radius x) (tx : T x) : B x := by
    rcases tx with hx'|⟨U,hU,ux⟩
    · exact hx'.1
    · exact Classical.byContradiction (fun h => Nat.not_le_of_lt hx (hU.2.2 x ux h))
  refine ⟨T,?_,⟨?_,r,outside⟩,⟨L+r,?_⟩,?_⟩
  · apply Classical.byContradiction
    intro no
    apply large
    exact ⟨L,fun x bx => hL x (Classical.byContradiction (fun n => no ⟨x,.inl ⟨bx,n⟩⟩))⟩
  · intro x tx
    rcases tx with hx|⟨U,hU,ux⟩
    · obtain ⟨R,hR⟩ := one x
      obtain ⟨U,hU,ux,_⟩ := hR R (Nat.le_refl _) hx
      exact ⟨(hU.1 _ ux).1,.inl hx.1⟩
    · exact ⟨(hU.1 _ ux).1,(hU.1 _ ux).2.1⟩
  · intro x hx
    exact ⟨outside x (by omega),fun bx => .inl ⟨bx,fun e => by have := hL x e; omega⟩⟩
  · intro x tx
    by_cases bx : B x
    · by_cases inside : radius x ≤ K+L+1
      · obtain ⟨U,hU,_,quota⟩ := hr r (Nat.le_refl _) x inside (dead x tx bx)
        exact quota.mono (fun y _ uy => sub U hU y uy)
      · apply (hK x (by omega) bx).mono
        intro y e by'
        exact .inl ⟨by',fun hy => by have := radius_adj e.symm; have := hL _ hy; omega⟩
    · rcases tx with hx|⟨U,hU,ux⟩
      · exact False.elim (bx hx.1)
      · exact (hU.2.1 x ux bx).mono (fun y _ uy => sub U hU y uy)

#print axioms Burn.make
end Arena.Exterior
