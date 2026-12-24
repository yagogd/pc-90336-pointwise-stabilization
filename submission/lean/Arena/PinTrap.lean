import Arena.PinShield

/-! If the residual has no full front towards X, high components
of the crest which fail to go across the X cut have no *strict*
excess. The cutoff here is allowed to depend on the target section. -/
namespace Arena.Pinned
open Arena.Slope Arena.Point

def Trap (P : Site → Prop) (X Y : Site) (i A : Int) (x : Site) : Prop :=
  (P x ∧ A ≤ projection Y x) ∧
  ∀ t, Reach (fun w => P w ∧ A ≤ projection Y w) x t → i < projection X t

variable {b c a : Field} {xs : List (Site × Nat)} {H g h f : Signed}
  {p q D J : Nat} {X Y x y z : Site} {i j A k m : Int} {P Q : Site → Prop}

theorem Trap.far (h : Trap P X Y i A x) : i < projection X x :=
  h.2 _ (.base h.1)

theorem Trap.next (h : Trap P X Y i A x) (e : Adj x y)
    (hy : P y) (high : A ≤ projection Y y) : Trap P X Y i A y :=
  ⟨⟨hy,high⟩,fun t path => h.2 t (((Reach.base h.1).step e ⟨hy,high⟩).trans path)⟩

theorem Trap.across (h : Trap P X Y i A x)
    (r : Reach (fun w => P w ∧ A ≤ projection Y w) x y) : Trap P X Y i A y :=
  ⟨r.finish,fun _ path => h.2 _ (r.trans path)⟩

theorem contact_quota (phase : PhaseData b c p q f) (good : Good b h)
    (eq : h x - f x = m)
    (around : ∀ y, Adj x y → h y - f y ≤ m ∧ (h y - f y = m → P y)) :
    Quota c P x := by
  have pay (y : Site) (e : Adj x y) : h y + (off P y : Int) ≤ f y + m := by
    obtain ⟨hy,hit⟩ := around _ e
    by_cases mem : P y
    · simp [off,mem]; omega
    · have ne : h y - f y ≠ m := fun hh => mem (hit hh)
      simp only [off,ite_eq_right mem,Int.natCast_one]; omega
  have := pay (E x) (.inl rfl)
  have := pay (W x) (.inr (.inl rfl))
  have := pay (N x) (.inr (.inr (.inl rfl)))
  have := pay (S x) (.inr (.inr (.inr rfl)))
  have hr := phase.residual x
  have hg := good x
  unfold At at hg
  unfold res at hr
  unfold Quota incoming
  omega

theorem Peak.larger (peak : Peak H f m X Y) (det : determinant X Y ≠ 0)
    (sh : SlopeBound H D) (sf : SlopeBound f J) (i A : Int) :
    ∃ B, ∀ x, i ≤ projection X x → A ≤ projection Y x → H x - f x ≤ B := by
  obtain ⟨R,hr⟩ := peak.2
  obtain ⟨z,hz⟩ := depth_exists det (max (R-i) (R-A))
  unfold depth at hz
  let t := vec z O
  refine ⟨m+(J*radius z : Nat)+(D*radius t : Nat),fun x hx hy => ?_⟩
  have large := hr (shift x z) (by unfold depth; rw [projection_shift,projection_shift]; omega)
  have := sf.drift x z
  have hi := sh.drift (shift x z) t
  rw [shift_assoc,show shift z t = O from plus_vec z O,shift_O] at hi
  omega

theorem trap_ceiling (phase : PhaseData b c p q f) (rec' : Recurrent c) (good : Good b H)
    (det : determinant X Y ≠ 0) (sh : SlopeBound H D) (sf : SlopeBound f J)
    (peak : Peak H f m X Y) (no : ¬FullFront c X) (i A : Int) :
    ∃ L : Int, ∀ x, Trap (Crest H f m) X Y i A x → L ≤ projection Y x → H x - f x ≤ m := by
  let T := Trap (Crest H f m) X Y i A
  let P (x) := T x ∧ m < H x - f x
  obtain ⟨B,hB⟩ := peak.larger det sh sf i A
  by_cases esc : Often P (projection Y)
  · obtain ⟨n,freq,R,cut⟩ := often_max (g:=fun x => H x - f x) (i:=m+1) esc
      (fun x hx => hB x (Int.le_of_lt hx.1.far) hx.1.1.2) (fun _ hx => by have := hx.2; omega)
    obtain ⟨K,hK⟩ := peak.2
    let C (x) := P x ∧ H x - f x = n ∧ K ≤ projection Y x
    have low : Floored C X := ⟨i,fun x hx => Int.le_of_lt hx.1.1.far⟩
    have high : Capped C X := by
      refine ⟨K,fun x hx => Int.le_of_not_gt (fun e => ?_)⟩
      have := hK x (by unfold depth; have := hx.2.2; omega)
      exact Int.not_le_of_gt hx.1.2 this
    have pay (x : Site) (hx : C x) (t : max (max A K) R + radius Y ≤ projection Y x) :
        Quota c C x := by
      apply contact_quota phase good hx.2.1
      intro y e
      have := projection_step Y e.symm
      by_cases over : m < H y - f y
      · have hy : P y := ⟨hx.1.1.next e (Int.le_of_lt over) (by omega),over⟩
        exact ⟨cut y hy (by omega),fun e => ⟨hy,e,by omega⟩⟩
      · have := hx.2.1
        have := hx.1.2
        exact ⟨by omega,fun he => False.elim (by omega)⟩
    obtain ⟨L,hL⟩ := no_strip_escape phase.stable rec' phase.per phase.hp phase.hq
      (det_nz det) no low high _ pay
    obtain ⟨x,⟨px,nx⟩,t⟩ := freq (max (L+1) K)
    have := hL x ⟨px,nx,by omega⟩
    omega
  · obtain ⟨L,hL⟩ := Classical.not_forall.mp esc
    exact ⟨L,fun x hx t => Int.le_of_not_gt (fun e => hL ⟨x,⟨hx,e⟩,t⟩)⟩

end Arena.Pinned
