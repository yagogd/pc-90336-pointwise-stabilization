import Arena.PointWallCross

/-! Strict excursions in the absence of an inward full front.
There is no sign condition on the cost in this lemma. -/
namespace Arena.Pinned
open Arena.Point Arena.Slope

variable {b c a : Field} {xs : List (Site × Nat)} {H h f : Signed}
  {p q D J B R : Nat} {X Y z : Site} {i j A m L : Int}

theorem cross_clear (phase : PhaseData b c p q f) (rec' : Recurrent c)
    (env : Finite.PinnedEnvelope b (Finite.sources xs) a H)
    (det : determinant X Y ≠ 0) (hd : GradientBound b D) (sf : SlopeBound f J)
    (fixed : Fixed H f m X Y) (no : ¬FullFront c X) (i A : Int) :
    ∃ L, Crosses H f m X Y i A L := by
  let T := Trap (Crest H f (m+1)) X Y i A
  have peak := fixed.peak det
  by_cases esc : Often T (projection Y)
  · obtain ⟨B,hB⟩ := peak.larger det (env.localize.slope hd) sf i A
    obtain ⟨n,freq,R,cut⟩ := often_max (g:=fun x => H x - f x) (i:=m+1) esc
      (fun x hx => hB x (Int.le_of_lt hx.far) hx.1.2) (fun _ hx => hx.1.1)
    obtain ⟨K,hK⟩ := peak.2
    let C (x) := T x ∧ H x - f x = n ∧ K ≤ projection Y x
    have low : Floored C X := ⟨i,fun x hx => Int.le_of_lt hx.1.far⟩
    have high : Capped C X := by
      refine ⟨K,fun x hx => Int.le_of_not_gt (fun e => ?_)⟩
      have := hK x (by unfold depth; have := hx.2.2; omega)
      have := hx.1.1.1
      unfold Crest at this
      omega
    have pay (x : Site) (hx : C x) (t : max (max A K) R + radius Y ≤ projection Y x) :
        Quota c C x := by
      apply contact_quota phase env.localize.good hx.2.1
      intro y e
      have := projection_step Y e.symm
      by_cases over : m+1 ≤ H y - f y
      · have hy : T y := hx.1.next e over (by omega)
        exact ⟨cut y hy (by omega),fun e => ⟨hy,e,by omega⟩⟩
      · have := hx.2.1
        have := hx.1.1.1
        unfold Crest at this
        exact ⟨by omega,fun he => False.elim (by omega)⟩
    obtain ⟨L,hL⟩ := no_strip_escape phase.stable rec' phase.per phase.hp phase.hq
      (det_nz det) no low high _ pay
    obtain ⟨x,⟨px,nx⟩,t⟩ := freq (max (L+1) K)
    have := hL x ⟨px,nx,by omega⟩
    omega
  · obtain ⟨L,hL⟩ := Classical.not_forall.mp esc
    exact ⟨max L A,crosses_of_no_trap (fun x hx t => hL ⟨x,hx,by omega⟩) (by omega)⟩

theorem pull_free (phase : PhaseData b c p q f)
    (strip : ∀ x, Alt.Escape c B (neg X) Y x)
    (good : Good b H) (phys : Physical b h)
    (le : ∀ x, h x ≤ H x+1) (hit : h z - f z = m+1)
    (tall : L+radius Y+B ≤ projection Y z)
    (across : Crosses H f m X Y i A L) (up : A ≤ L) :
    ArmTo (Crest (fun x => max (H x) (h x)) f (m+1)) X Y z i A := by
  apply Classical.byContradiction
  intro fail
  let G := fun x => max (H x) (h x)
  let T := Trap (Crest G f (m+1)) X Y i A
  have root : T z := ⟨⟨by unfold Crest G; omega,by omega⟩,
    fun t r => Int.lt_of_not_ge (fun e => fail ⟨t,r,e⟩)⟩
  have cut (x) (hx : T x) (high : L ≤ projection Y x) : G x - f x ≤ m+1 :=
    trap_of_excess across.no_trap (fun _ => Int.le_max_left ..)
      (fun x => by have := le x; unfold G; omega) hx high
  have pay (w : Site) (hw : T w) (_ : i - radius X + radius X ≤ projection X w)
      (lo : -(B:Int) ≤ projection Y w - projection Y z)
      (_ : projection Y w - projection Y z ≤ B) : Quota c T w := by
    have eq := Int.le_antisymm (cut w hw (by omega)) hw.1.1
    apply contact_quota phase (good.join phys.1) eq
    intro x e
    have := projection_step Y e.symm
    by_cases c' : m+1 ≤ G x - f x
    · have h : T x := hw.next e c' (by omega)
      exact ⟨cut x h (by omega),fun _ => h⟩
    · unfold G at c'
      exact ⟨by omega,fun he => False.elim (by omega)⟩
  obtain ⟨x,hx,_,lt,_⟩ := pull_contact (strip z) (i-radius X) root
    (by have := root.far; omega) pay
  have := hx.far
  omega

#print axioms cross_clear
#print axioms pull_free
end Arena.Pinned
