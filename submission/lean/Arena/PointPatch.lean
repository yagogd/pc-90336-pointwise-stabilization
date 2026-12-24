import Arena.PointFiniteRise

/-!
Localized unions of periodic copies of a finite fort. All supports meeting
the requested region are used, so tangent periodicity of a requested
band is preserved without choosing any fundamental interval on it.
-/
namespace Arena.Point

open Arena.Slope

variable {b c : Field} {a f g h : Signed} {p q D r : Nat} {n m x y z u X Y v w i t : Site}
variable {P A : Site → Prop}

def Patch (p q : Nat) (P A : Site → Prop) (x : Site) : Prop :=
  ∃ i, P (moveBy p q i x) ∧ ∃ y, P (moveBy p q i y) ∧ A y

theorem Patch.sub (h : Patch p q P A x) : Indexed p q (Foot p q P) x := by
  obtain ⟨i,hx,_⟩ := h
  exact ⟨_,hx,rep_move ..⟩

theorem patch_eq (hp : 0 < p) (hq : 0 < q) (hx : A x) :
    Patch p q P A x ↔ Indexed p q (Foot p q P) x := by
  refine ⟨Patch.sub,?_⟩
  rintro ⟨z,hz,eq⟩
  obtain ⟨i,hi⟩ := same_rep hp hq eq.symm
  subst z
  exact ⟨i,hz,x,hz,hx⟩

theorem patch_flag (hp : 0 < p) (hq : 0 < q) (hx : A x) :
    flag (Patch p q P A) x = flag (Indexed p q (Foot p q P)) x := by
  by_cases a : Patch p q P A x
  · rw [flag_one a,flag_one ((patch_eq hp hq hx).mp a)]
  · rw [flag_zero a,flag_zero (mt (patch_eq hp hq hx).mpr a)]

theorem Patch.quota (h : Patch p q P A x)
    (per : ∀ x j, a (moveBy p q j x) = a x) (small : SmallMask a P) :
    SQuota a (Patch p q P A) x := by
  obtain ⟨i,hx,meet⟩ := h
  exact (SQuota.move per (small.quota _ hx)).mono (fun _ _ hz => ⟨i,hz,meet⟩)

theorem Patch.move (h : Patch p q P A x) (j : Site)
    (closed : ∀ y, A y → A (moveBy p q j y)) : Patch p q P A (moveBy p q j x) := by
  obtain ⟨i,hx,y,hy,ay⟩ := h
  exact ⟨shift (neg j) i,by rw [← move_add,move_back]; exact hx,
    _,by rw [← move_add,move_back]; exact hy,closed _ ay⟩

theorem patch_cyl (hp : 0 < p) (hq : 0 < q) (P : Site → Prop) (r : Nat) (t : Site) :
    Cyl (lattice p q t) (flag (Patch p q P (fun z => (level p q t z).natAbs ≤ r))) := by
  intro x
  let A (z : Site) := (level p q t z).natAbs ≤ r
  have inv (y : Site) : A (moveBy p q t y) ↔ A y := by
    simp only [A,move_shift,level_cyl hp hq t y]
  have oppos (y : Site) (hy : A y) : A (moveBy p q (neg t) y) := by
    apply (inv _).mp
    have e : moveBy p q t (moveBy p q (neg t) y) = y := by
      have e := move_back p q (neg t) y
      simpa only [neg,Int.neg_neg] using e
    rwa [e]
  have e : Patch p q P A (moveBy p q t x) ↔ Patch p q P A x := by
    refine ⟨fun h => ?_,fun h => h.move t (fun y => (inv y).mpr)⟩
    have g := h.move (neg t) oppos
    rwa [move_back] at g
  change flag (Patch p q P A) (moveBy p q t x) = flag (Patch p q P A) x
  by_cases a : Patch p q P A x
  · rw [flag_one a,flag_one (e.mpr a)]
  · rw [flag_zero a,flag_zero (mt e.mp a)]

theorem Patch.disk (h : Patch p q P (fun z => radius z ≤ r) x)
    (cap : ∀ z, P z → radius z ≤ D) : radius x ≤ r+D+D := by
  obtain ⟨i,hx,y,hy,ay⟩ := h
  have := cap _ hx
  have := cap _ hy
  simp only [radius,moveBy] at *
  omega

theorem Patch.stripe (h : Patch p q P (fun z => (level p q t z).natAbs ≤ r) x)
    (hp : 0 < p) (hq : 0 < q) (cap : ∀ z, P z → (level p q t z).natAbs ≤ D) :
    (level p q t x).natAbs ≤ r+D+D := by
  obtain ⟨i,hx,y,hy,ay⟩ := h
  have a := cap _ hx
  have d := cap _ hy
  rw [level_affine hp hq t] at a d
  omega

theorem SmallMask.disk (h : SmallMask (res b f) P) (hp : 0 < p) (hq : 0 < q)
    (per : Axial b p q) (aff : Affine p q v f) (real : Local b f) :
    Local b (raise f (Indexed p q (Foot p q P))) := by
  obtain ⟨B,hB⟩ := h.finite
  intro r
  let A (z : Site) := radius z ≤ r
  let M := Patch p q P A
  have good : Good b (raise f M) :=
    good_raise real.good (fun _ hx => Patch.quota hx (aff.res per) h)
  have old : ∃ T : Nat, ∀ x, T < radius x → f x = raise f M x := by
    refine ⟨r+B+B,?_⟩
    intro x big
    have e : ¬ M x := fun hx => Nat.not_le_of_lt big (Patch.disk hx hB)
    rw [raise,flag_zero e,Int.add_zero]
  obtain ⟨u,hu,fit⟩ := real.modify good old r
  refine ⟨u,hu,?_⟩
  intro x hx
  rw [fit x hx,raise,raise,patch_flag hp hq (show A x from hx)]

theorem SmallMask.band (h : SmallMask (res b f) P) (hp : 0 < p) (hq : 0 < q)
    (per : Axial b p q) (aff : Affine p q v f) (real : Band b p q t f) :
    Band b p q t (raise f (Indexed p q (Foot p q P))) := by
  obtain ⟨B,hB⟩ := h.finite
  obtain ⟨L,hL⟩ := level_ball p q t B
  obtain ⟨D,slope⟩ := (level_affine hp hq t).slope_bound hp hq
  intro r
  let A (z : Site) := (level p q t z).natAbs ≤ r
  let M := Patch p q P A
  obtain ⟨u,hu,hc,fit⟩ := real (r+L+L+D)
  have quota (x : Site) (hx : M x) : SQuota (res b u) M x := by
    have short := Patch.stripe hx hp hq (fun z hz => hL _ (hB z hz))
    have same (y : Site) (e : Adj x y) : u y = f y := by
      apply fit
      have := slope x y e
      have := slope y x e.symm
      omega
    have eq : res b u x = res b f x := by
      rw [res,res,fit x (by omega),same _ (.inl rfl),same _ (.inr (.inl rfl)),
        same _ (.inr (.inr (.inl rfl))),same _ (.inr (.inr (.inr rfl)))]
    unfold SQuota
    rw [eq]
    exact Patch.quota hx (aff.res per) h
  refine ⟨raise u M,⟨good_raise hu.1 quota,?_⟩,?_,?_⟩
  · obtain ⟨K,hK⟩ := hu.2
    exact ⟨K+1,fun x => Int.add_le_add (hK x) (flag_range M x).2⟩
  · intro x
    rw [raise,raise,hc x,patch_cyl hp hq P r t x]
  · intro x hx
    rw [raise,raise,fit x (by omega),patch_flag hp hq (show A x from hx)]

end Arena.Point
