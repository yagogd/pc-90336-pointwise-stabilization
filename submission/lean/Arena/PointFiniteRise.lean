import Arena.PointCommon

/-!
A finite fort of a signed periodic residual induces an allowed rise on its
entire footprint, simultaneously in every orientation. This includes the
singleton witnessing a negative residual.
-/
namespace Arena.Point

open Arena.Slope

variable {b c : Field} {a f g H : Signed} {p q D : Nat} {n m x y z u X Y v w i : Site}
variable {P : Site → Prop}

structure SmallMask (a : Signed) (P : Site → Prop) : Prop where
  ne : ∃ x, P x
  finite : ∃ r : Nat, ∀ x, P x → radius x ≤ r
  quota : ∀ x, P x → SQuota a P x

def Foot (p q : Nat) (P : Site → Prop) (r : Site) : Prop :=
  ∃ x, P x ∧ repOf p q x = r

def Split (b : Field) (p q : Nat) (f : Signed) : Prop :=
  ∃ c, PhaseData b c p q f ∧ Recurrent c

theorem small_or_split (hp : 0 < p) (hq : 0 < q)
    (per : Axial b p q) (aff : Affine p q v f) (good : Good b f) :
    (∃ P, SmallMask (res b f) P) ∨ Split b p q f := by
  by_cases small : ∃ P, SmallMask (res b f) P
  · exact .inl small
  have pos (x : Site) : 0 ≤ res b f x := by
    apply Int.le_of_not_gt
    intro low
    let P (y : Site) := y = x
    apply small
    refine ⟨P,⟨x,rfl⟩,⟨radius x,fun _ e => by rw [show _ = x from e]; exact Nat.le_refl _⟩,?_⟩
    intro y e
    rw [show y = x from e]
    unfold SQuota incoming
    have := off_le_one P (E x)
    have := off_le_one P (W x)
    have := off_le_one P (N x)
    have := off_le_one P (S x)
    omega
  have data := data_of_nonnegative hp hq per aff good pos
  refine .inr ⟨_,data,?_⟩
  intro F fort r
  apply Classical.byContradiction
  intro fin
  apply small
  refine ⟨fun x => F x = true,fort.1,⟨r,fun x hx =>
    Nat.le_of_not_gt (fun e => fin ⟨x,hx,e⟩)⟩,?_⟩
  intro x hx
  have qx := quota_fort fort hx
  unfold Quota at qx
  unfold SQuota
  rw [data.residual]
  dsimp only at qx ⊢
  have := pos x
  omega

theorem SmallMask.cap (h : SmallMask a P) (n : Site) : Capped P n := by
  obtain ⟨r,small⟩ := h.finite
  obtain ⟨B,hB⟩ := bound_list (fun x => (projection n x).toNat) (fortSquare r)
  exact ⟨B,fun x hx => by have := hB _ (radius_mem (small x hx)); omega⟩

theorem SQuota.move (per : ∀ x j, a (moveBy p q j x) = a x)
    (h : SQuota a P (moveBy p q i x)) : SQuota a (fun y => P (moveBy p q i y)) x := by
  have e : off (fun y => P (moveBy p q i y)) = fun y => off P (shift y (disp p q i)) := rfl
  unfold SQuota at *
  rw [e,shift_inc]
  rw [per] at h
  exact h

theorem chosen_height (top : Capped P n) (p q : Nat) :
    ∃ H : Signed, (∀ x, P x → projection n x ≤ H (repOf p q x)) ∧ ∀ x,
      Indexed p q (Foot p q P) x →
      ∃ z, P z ∧ repOf p q z = repOf p q x ∧ projection n z = H (repOf p q x) := by
  obtain ⟨B,bound⟩ := top
  have ex (r : Site) : ∃ k : Int, Foot p q P r →
      (∀ y, P y → repOf p q y = r → projection n y ≤ k) ∧
      ∃ z, P z ∧ repOf p q z = r ∧ projection n z = k := by
    by_cases hit : Foot p q P r
    · obtain ⟨x,hx,e⟩ := hit
      obtain ⟨z,hz,best⟩ := intMax (fun y => P y ∧ repOf p q y = r)
        (projection n) x ⟨hx,e⟩ B (fun y h => bound y h.1)
      exact ⟨_,fun _ => ⟨fun y hy ey => best _ ⟨hy,ey⟩,z,hz.1,hz.2,rfl⟩⟩
    · exact ⟨0,fun h => False.elim (hit h)⟩
  obtain ⟨H,h⟩ := Classical.axiomOfChoice ex
  exact ⟨H,fun x hx => (h _ ⟨x,hx,rfl⟩).1 x hx rfl,fun _ hx => (h _ hx).2⟩

theorem SmallMask.side (h : SmallMask a P) (hp : 0 < p) (hq : 0 < q)
    (per : ∀ x j, a (moveBy p q j x) = a x)
    (top : ∀ x, P x → projection Y x ≤ H (repOf p q x))
    (mark : ∀ x, Indexed p q (Foot p q P) x →
      ∃ z, P z ∧ repOf p q z = repOf p q x ∧ projection Y z = H (repOf p q x))
    (X : Site) : SSide a p q X Y (Foot p q P) H := by
  let T (u : Site) := P u ∧ projection Y u = H (repOf p q u)
  have cap : Capped T (neg X) := (h.cap (neg X)).mono (fun _ hx => hx.1)
  obtain ⟨M,down,hit⟩ := chosen_height cap p q
  let L (r : Site) := -M r
  refine ⟨L,?_⟩
  intro x hx
  obtain ⟨u,hu,ru,first⟩ := mark x hx
  have tu : T u := ⟨hu, by rw [ru]; exact first⟩
  obtain ⟨z,hz,rz,last⟩ := hit u ⟨u,tu,rfl⟩
  have ez := rz.trans ru
  obtain ⟨i,ei⟩ := same_rep hp hq ez.symm
  have zl : projection X z = L (repOf p q x) := by
    unfold L
    rw [projection_neg,ru] at last
    omega
  have zh : projection Y z = H (repOf p q x) := hz.2.trans (congrArg H ez)
  subst z
  apply (SQuota.move per (h.quota _ hz.1)).mono
  intro y _ hy
  have g := top _ hy
  rw [rep_move] at g
  rw [projection_move] at zh zl g
  refine ⟨⟨_,hy,rep_move ..⟩,by omega,?_⟩
  intro tie
  have act : T (moveBy p q i y) := ⟨hy,by rw [projection_move,rep_move]; omega⟩
  have d := down _ act
  rw [projection_neg,projection_move,rep_move] at d
  change -M (repOf p q y) ≤ _
  omega

theorem SmallMask.up (h : SmallMask (res b f) P) (hp : 0 < p) (hq : 0 < q)
    (per : Axial b p q) (aff : Affine p q v f)
    (X Y : Site) (dual : Bool) :
    Up b p q X Y dual f (raise f (Indexed p q (Foot p q P))) := by
  obtain ⟨H,top,mark⟩ := chosen_height (h.cap Y) p q
  obtain ⟨x,hx⟩ := h.ne
  exact ⟨Foot p q P,⟨x,x,hx,rfl⟩,⟨H,h.side hp hq (aff.res per) top mark X,
    fun _ => h.side hp hq (aff.res per) top mark (neg X)⟩,rfl⟩

end Arena.Point
