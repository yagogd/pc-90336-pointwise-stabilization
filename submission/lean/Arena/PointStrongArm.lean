import Arena.PinAcross

/-!
A positive longitudinal cost rules out even a trapped *strict* excess,
regardless of the presence of parallel full fronts. Maximize its height,
then realize just one of the late maxima by a physical competitor.
-/
namespace Arena.Pinned

open Arena.Slope Arena.Point

variable {b c a : Field} {xs : List (Site × Nat)} {H g h f : Signed}
  {p q D J r : Nat} {X Y x y z u : Site} {i j A k m K L U : Int} {P Q : Site → Prop}
  {dx dy : Bool}

theorem cost_shift (cost : Coercive (Cone X Y) f Y)
    (det : determinant X Y ≠ 0) (sf : SlopeBound f J) (i A U : Int) :
    Capped (fun x => i ≤ projection X x ∧ A ≤ projection Y x ∧ f x ≤ U) Y := by
  obtain ⟨z,hz⟩ := depth_exists det (max (-i) (-A))
  obtain ⟨B,hB⟩ := cost (U + (J*radius z : Nat))
  refine ⟨B - projection Y z,?_⟩
  rintro x ⟨hx,hy,le⟩
  have cmp := hB (shift x z) ⟨by
    unfold Cone
    rw [projection_shift,projection_shift]
    unfold depth at hz
    omega,by have := sf.drift x z; omega⟩
  rw [projection_shift] at cmp
  omega

theorem trap_positive (phase : PhaseData b c p q f)
    (cost : Coercive (Cone X Y) f Y) (det : determinant X Y ≠ 0)
    (sh : SlopeBound H D) (sf : SlopeBound f J) (peak : Peak H f m X Y)
    (block : ¬ReverseOffer c p q X Y dx)
    (real : ∀ z, ∃ h, Physical b h ∧ (∀ x, h x ≤ H x) ∧ h z = H z) (i A : Int) :
    ∃ L : Int, ∀ x, Trap (Crest H f (m+1)) X Y i A x → L ≤ projection Y x → False := by
  let T := Trap (Crest H f (m+1)) X Y i A
  by_cases esc : Often T (projection Y)
  · obtain ⟨B,hB⟩ := peak.larger det sh sf i A
    obtain ⟨n,freq,R,cut⟩ := often_max (g:=fun x => H x - f x) (i:=m+1) esc
      (fun x hx => hB x (Int.le_of_lt hx.far) hx.1.2) (fun _ hx => hx.1.1)
    obtain ⟨K,hK⟩ := peak.2
    let W := max (max A K) R
    obtain ⟨z,⟨tz,eq⟩,deep⟩ := freq (W + armBudget p q Y)
    obtain ⟨h,hh,le,atZ⟩ := real z
    let C (x) := T x ∧ h x - f x = n ∧ W ≤ projection Y x
    have root : C z := ⟨tz,by rw [atZ,eq],by omega⟩
    have lo : Floored C X := ⟨i,fun _ e => Int.le_of_lt e.1.far⟩
    have right : Capped C X := by
      refine ⟨K,fun x hx => Int.le_of_not_gt (fun e => ?_)⟩
      have := hK x (by unfold depth; have := hx.2.2; unfold W at this; omega)
      have := hx.1.1.1
      unfold Crest at this
      omega
    obtain ⟨V,hV⟩ := hh.2
    have high : Capped C Y := (cost_shift cost det sf i A (V-n)).mono (by
      intro x hx
      exact ⟨Int.le_of_lt hx.1.far,hx.1.1.2,by have := hV x; have := hx.2.1; omega⟩)
    have pay (x : Site) (hx : C x)
        (t : projection Y z - armBudget p q Y + radius Y ≤ projection Y x) : Quota c C x := by
      apply contact_quota phase hh.1 hx.2.1
      intro y e
      have hy : W ≤ projection Y y := by have := projection_step Y e.symm; omega
      have := le y
      by_cases over : m+1 ≤ H y - f y
      · have ty : T y := hx.1.next e over (by unfold W at hy; omega)
        exact ⟨Int.le_trans (Int.sub_le_sub_right this _) (cut y ty (by unfold W at hy; omega)),
          fun he => ⟨ty,he,hy⟩⟩
      · have more := tz.1.1
        unfold Crest at more
        exact ⟨by omega,fun he => False.elim (by omega)⟩
    exact False.elim (block (reverse_offer phase.per phase.hp phase.hq root high lo
      (fun _ => right) pay))
  obtain ⟨L,stop⟩ := Classical.not_forall.mp esc
  exact ⟨L,fun x tx hx => stop ⟨x,tx,hx⟩⟩

theorem Trap.congr_below (h : Trap P X Y i A x) (keep : ∀ z, Q z → P z)
    (qx : Q x) : Trap Q X Y i A x :=
  ⟨⟨qx,h.1.2⟩,fun _ path => h.2 _ (path.mono (fun _ e => ⟨keep _ e.1,e.2⟩))⟩

theorem trap_of_excess (bound : ∀ x, Trap (Crest H f (m+1)) X Y i A x →
      L ≤ projection Y x → False)
    (le : ∀ x, H x ≤ h x) (hi : ∀ x, h x ≤ H x + 1)
    (tx : Trap (Crest h f (m+1)) X Y i A x) (tall : L ≤ projection Y x) :
    h x - f x ≤ m+1 := by
  apply Int.le_of_not_gt
  intro over
  apply bound x _ tall
  apply tx.congr_below
  · intro y hy
    unfold Crest at *
    have := le y
    omega
  · unfold Crest
    have := hi x
    omega

end Arena.Pinned
