import Arena.PinFinite

/-! The negative strip trial deliberately ignores all quotas outside
a chosen width. Adding every missing mandatory site there preserves
any real witness. The converse needs a confined elimination process. -/

namespace Arena.Exterior
open Arena.Point Arena.Slope

def Relax (c : Signed) (A B E W : Set) : Prop :=
  ∃ T : Set, (∃ x, T x) ∧ Admissible A B E T ∧ Eventual B T ∧
    (∀ x, ¬ W x → (T x ↔ B x)) ∧ ∀ x, T x → W x → SQuota c T x

variable {c : Signed} {A B E W T : Set} {x y : Site}

theorem Change.relax (h : Change c A B E) (ins : ∀ x, A x → W x)
    (wide : ∀ x, E x → W x) : Relax c A B E W := by
  obtain ⟨T,⟨z,tz⟩,leg,⟨R,eq⟩,quota⟩ := h
  let U (x : Site) := T x ∨ (B x ∧ ¬ W x)
  have old (x : Site) (hx : T x) : U x := .inl hx
  have above (x : Site) (hx : R < radius x) (ux : U x) : B x :=
    ux.elim (eq x hx).mp And.left
  refine ⟨U,⟨z,old z tz⟩,⟨?_,R,above⟩,⟨R,fun x hx =>
    ⟨above x hx,fun e => old x ((eq x hx).mpr e)⟩⟩,?_,?_⟩
  · intro x ux
    exact ux.elim (leg.1 x) (fun h => ⟨fun a => h.2 (ins _ a),.inl h.1⟩)
  · intro x hx
    refine ⟨fun ux => ?_,fun bx => .inr ⟨bx,hx⟩⟩
    exact ux.elim (fun tx => (leg.1 x tx).2.resolve_right (fun e => hx (wide _ e))) And.left
  · intro x ux wx
    exact (quota _ (ux.resolve_right (fun e => e.2 wx))).mono (fun y _ => old y)

theorem Relax.make (h : Relax c A B E W) (tail : ValidTail c B)
    (large : ¬ Bounded B) (inside : ∀ x, Burn c A B E x → W x) (wide : ∀ x, E x → W x) :
    Change c A B E := by
  obtain ⟨T,_,leg,⟨R,eq⟩,_,pay⟩ := h
  apply Burn.make tail large
  refine ⟨R,fun x hx => Nat.le_of_not_gt (fun gt => ?_)⟩
  apply Burn.avoid leg _ ((eq _ gt).mpr hx.base) hx
  intro z tz why
  exact pay _ tz (why.elim (inside z) (fun nb => wide _ ((leg.1 z tz).2.resolve_left nb)))

theorem Relax.full (h : Relax c A B E W) (ins : ∀ x, B x → W x)
    (wide : ∀ x, E x → W x) : Change c A B E := by
  obtain ⟨T,ne,leg,eq,_,pay⟩ := h
  exact ⟨T,ne,leg,eq,fun z tz => pay _ tz ((leg.1 z tz).2.elim (ins z) (wide z))⟩

theorem Change.tail (h : Change c A B E) : ValidTail c B := by
  obtain ⟨T,_,_,⟨R,eq⟩,quota⟩ := h
  refine ⟨R+1,fun x hx bx => ?_⟩
  apply (quota x ((eq x (by omega)).mpr bx)).mono
  intro y e ty
  exact (eq y (by have := radius_adj e.symm; omega)).mp ty

end Arena.Exterior
