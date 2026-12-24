import Arena.PointWall

/-! A competing field reaching deep within the quadrant produces one
of the two walls. The hypotheses on strict excursions refer only to
the proposed envelope, and do not depend on the competitor. -/
namespace Arena.Pinned

open Arena.Slope Arena.Point

def Spills (H f : Signed) (m : Int) (X Y : Site) (i A L : Int) : Prop :=
  ∀ x, f x + m < H x → L ≤ projection Y x → ∀ K : Int,
    ∃ t, Reach (fun w => f w + m < H w ∧ A ≤ projection Y w) x t ∧
      (projection X t ≤ i ∨ K ≤ projection Y t)

def Crosses (H f : Signed) (m : Int) (X Y : Site) (i A L : Int) : Prop :=
  ∀ x, f x + m < H x → L ≤ projection Y x →
    ArmTo (Crest H f (m+1)) X Y x i A

variable {b c a : Field} {H h f : Signed} {P Q : Site → Prop}
  {X Y z : Site} {i j M A m K L : Int} {p q D J : Nat} {dx dy : Bool}

theorem Crosses.no_trap (c : Crosses H f m X Y i A L) :
    ∀ x, Trap (Crest H f (m+1)) X Y i A x → L ≤ projection Y x → False := by
  intro x r hi
  obtain ⟨t,path,low⟩ := c x (by have := r.1.1; unfold Crest at this; omega) hi
  exact Int.not_le_of_gt (r.2 t path) low

theorem crosses_of_no_trap
    (c : ∀ x, Trap (Crest H f (m+1)) X Y i A x → L ≤ projection Y x → False)
    (floor : A ≤ L) : Crosses H f m X Y i A L := by
  intro x hx high
  apply Classical.byContradiction
  intro fail
  exact c x ⟨⟨by unfold Crest; omega,by omega⟩,fun v r =>
    Int.lt_of_not_ge (fun e => fail ⟨v,r,e⟩)⟩ high

theorem Crosses.spills (c : Crosses H f m X Y i A L) : Spills H f m X Y i A L := by
  intro x hx large K
  obtain ⟨z,r,s⟩ := c x hx large
  exact ⟨z,r.mono (by intro w hw; have := hw.1; unfold Crest at this; exact ⟨by omega,hw.2⟩),
    .inl s⟩

theorem bar_arm (phase : PhaseData b c p q f)
    (block : ¬ReverseOffer c p q X Y dx)
    (hH : Good b H) (hh : Good b h) (le : ∀ x, h x ≤ H x+1)
    (spill : Spills H f m X Y i A L) (lo : A ≤ L)
    (hit : h z - f z = m+1) (high : L + armBudget p q Y ≤ projection Y z)
    (cap : Capped (fun x => Crest (fun w => max (H w) (h w)) f (m+1) x ∧
      A ≤ projection Y x ∧ i < projection X x) X) :
    let P := Crest (fun x => max (H x) (h x)) f (m+1)
    ArmTo P X Y z i A ∨ ∀ K : Int, ∃ t,
         Reach (fun x => P x ∧ A ≤ projection Y x ∧ i < projection X x) z t ∧
         K ≤ projection Y t := by
  intro P
  by_cases left : ArmTo P X Y z i A
  · exact .inl left
  right
  let T (x) := P x ∧ A ≤ projection Y x
  have far (x) (hx : Reach T z x) : i < projection X x :=
    Int.lt_of_not_ge (fun e => left ⟨x,hx,e⟩)
  have fine (x) (hx : Reach T z x) :
      Reach (fun w => P w ∧ A ≤ projection Y w ∧ i < projection X w) z x := by
    induction hx with
    | base h0 => exact .base ⟨h0.1,h0.2,far _ (.base h0)⟩
    | step r e h0 ih => exact ih.step e ⟨h0.1,h0.2,far _ (r.step e h0)⟩
  intro N
  apply Classical.byContradiction; intro short
  have under (x) (hx : Reach T z x) : projection Y x < N :=
    Int.lt_of_not_ge (fun e => short ⟨x,fine x hx,e⟩)
  have ceil (x) (hx : Reach T z x) (hx' : L ≤ projection Y x) : H x ≤ f x + m := by
    apply Int.le_of_not_gt; intro over
    obtain ⟨y,ry,out⟩ := spill x over hx' N
    have toY : Reach T z y := hx.trans (ry.mono (by
      intro v hv
      have := hv.1
      exact ⟨by simp only [P,Crest]; omega,hv.2⟩))
    have := far _ toY
    have := under _ toY
    omega
  let S := Reach (fun x => P x ∧ projection Y z - armBudget p q Y ≤ projection Y x) z
  have inS : S z := .base ⟨by simp only [P,Crest]; omega,by omega⟩
  have into (x) (hx : S x) : Reach T z x :=
    hx.mono (fun _ hw => ⟨hw.1,by have := hw.2; omega⟩)
  have paid (x) (hx : S x) (top : projection Y z - armBudget p q Y + radius Y ≤ projection Y x) :
      Quota c S x := by
    have eq : max (H x) (h x) - f x = m+1 := by
      have := hx.finish.1
      simp only [P,Crest] at this
      have := le x
      have := ceil x (into x hx) (by omega)
      omega
    apply contact_quota phase (hH.join hh) eq
    intro y e
    have := projection_step Y e.symm
    by_cases large : P y
    · have sy : S y := hx.step e ⟨large,by omega⟩
      have := ceil y (into y sy) (by omega)
      have := le y
      exact ⟨by omega,fun _ => sy⟩
    · simp only [P,Crest] at large
      exact ⟨by omega,fun e => False.elim (large (Int.le_of_eq e.symm))⟩
  exact block (reverse_offer phase.per phase.hp phase.hq inS
    ⟨N,fun x hx => Int.le_of_lt (under _ (into _ hx))⟩
    ⟨i,fun x hx => Int.le_of_lt (far _ (into _ hx))⟩
    (fun _ => cap.mono (fun _ hx => (fine _ (into _ hx)).finish)) paid)

theorem upper_cap
    (cost : Coercive (Cone X Y) f X) (hh : Upper h) {R : Nat}
    (cut : ∀ x, Cone X Y R x → H x = f x + m) (tall : (R:Int) ≤ A) (i : Int) :
    Capped (fun x => Crest (fun w => max (H w) (h w)) f (m+1) x ∧
      A ≤ projection Y x ∧ i < projection X x) X := by
  obtain ⟨B,hB⟩ := hh
  obtain ⟨K,hK⟩ := cost (B-m-1)
  refine ⟨max R K,fun x hx => ?_⟩
  have := hx.2.1
  by_cases cx : (R:Int) ≤ projection X x
  · have := cut x ⟨cx,by omega⟩
    have := hx.1
    simp only [Crest] at this
    have := hB x
    have := hK x ⟨⟨by omega,by omega⟩,by omega⟩
    omega
  · omega

#print axioms bar_arm

end Arena.Pinned
