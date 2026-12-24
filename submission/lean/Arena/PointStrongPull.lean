import Arena.PointStrongArm

/-!
Arms across a positive-cost transition, both for the actual envelope
and for a competing physical field under its one-unit relaxation.
-/
namespace Arena.Pinned

open Arena.Slope Arena.Point

variable {b c a : Field} {xs : List (Site × Nat)} {H g h f : Signed}
  {p q D J r : Nat} {X Y x y z u : Site} {i j A k m K L U : Int} {P Q : Site → Prop}
  {dx dy : Bool}

theorem pull_positive (phase : PhaseData b c p q f) (det : determinant X Y ≠ 0)
    (sf : SlopeBound f J) (cost : Coercive (Cone X Y) f Y)
    (block : ¬ReverseOffer c p q X Y dx)
    (xa : Point.Axis c Q X Y dx K)
    (big : K ≤ L) (inc : ∀ x, L ≤ projection Y x → K ≤ projection X x → h x - f x = m → Q x)
    (physical : Physical b h) (le : ∀ x, h x ≤ H x) (hit : h z - f z = m)
    (tall : L ≤ projection Y z - armBudget p q Y) (up : A ≤ L)
    (cut : ∀ x, Trap (Crest H f m) X Y i A x → L ≤ projection Y x → H x - f x ≤ m) :
    ArmTo (Crest H f m) X Y z i A := by
  apply Classical.byContradiction
  intro fail
  let C (x) := h x - f x = m ∧ projection Y z - armBudget p q Y ≤ projection Y x
  let T := Reach C z
  have start : T z := Reach.base ⟨hit,by omega⟩
  have into (w) (hw : C w) : Crest H f m w ∧ A ≤ projection Y w :=
    ⟨by unfold Crest; have := le w; have := hw.1; omega,by have := hw.2; omega⟩
  have root : Trap (Crest H f m) X Y i A z :=
    ⟨into z start.finish,fun t path => Int.lt_of_not_ge (fun e => fail ⟨t,path,e⟩)⟩
  have trap (w) (hw : T w) : Trap (Crest H f m) X Y i A w := root.across (hw.mono into)
  have pay (w) (hw : T w)
      (high : projection Y z - armBudget p q Y + radius Y ≤ projection Y w) : Quota c T w := by
    apply contact_quota phase physical.1 hw.finish.1
    intro y e
    have yhigh := projection_step Y e.symm
    have bound : h y - f y ≤ m := by
      apply Int.le_of_not_gt
      intro over
      have hy : Crest H f m y := by unfold Crest; have := le y; omega
      have := cut y ((trap w hw).next e hy (by omega)) (by omega)
      have := le y
      omega
    exact ⟨bound,fun eq => hw.step e ⟨eq,by omega⟩⟩
  have cls (w) (hw : T w) (over : K ≤ projection X w) : Q w :=
    inc w (Int.le_trans tall hw.finish.2) over hw.finish.1
  have low : Floored T X := ⟨i,fun w hw => Int.le_of_lt (trap w hw).far⟩
  obtain ⟨B,hB⟩ := physical.2
  have high : Capped T Y := (cost_shift cost det sf i A (B-m)).mono (by
    intro w hw
    exact ⟨Int.le_of_lt (trap w hw).far,(into w hw.finish).2,
      by have := hB w; have := hw.finish.1; omega⟩)
  apply block (reverse_offer phase.per phase.hp phase.hq start high low _ pay)
  intro dual
  obtain ⟨B,hB⟩ := xa.1 dual
  refine ⟨max K B,fun w hw => ?_⟩
  by_cases over : K ≤ projection X w
  · have := hB w ⟨cls w hw over,Int.le_trans big (Int.le_trans tall hw.finish.2)⟩
    omega
  · omega


theorem pull_competitor (phase : PhaseData b c p q f) (det : determinant X Y ≠ 0)
    (sf : SlopeBound f J) (cost : Coercive (Cone X Y) f Y)
    (block : ¬ReverseOffer c p q X Y dx)
    (xa : Point.Axis c Q X Y dx K)
    (big : K ≤ L) (inc : ∀ x, L ≤ projection Y x → K ≤ projection X x → h x - f x = m+1 → Q x)
    (physical : Physical b h) (le : ∀ x, h x ≤ H x+1) (hit : h z - f z = m+1)
    (tall : L ≤ projection Y z - armBudget p q Y) (up : A ≤ L)
    (past : ∀ x, Trap (Crest H f (m+1)) X Y i A x → L ≤ projection Y x → False) :
    ArmTo (Crest (fun x => max (H x) (h x)) f (m+1)) X Y z i A := by
  apply pull_positive phase det sf cost block xa big inc physical (fun _ => Int.le_max_right ..)
    hit tall up
  exact fun _ trap high => trap_of_excess past (fun _ => Int.le_max_left ..)
    (fun x => by have := le x; omega) trap high

theorem upper_positive (env : Finite.PinnedEnvelope b (Finite.sources xs) a H)
    (peak : Peak H f m X Y) (hd : GradientBound b D) (sf : SlopeBound f J)
    (phase : PhaseData b c p q f) (det : determinant X Y ≠ 0)
    (polar : Polar c u) (block : ¬ReverseOffer c p q X Y dx)
    (tx : AxisTest b f (Cone X Y) X Y u D dx)
    (cost : Coercive (Cone X Y) f Y) (i : Int) :
    Extend H f m X Y i := by
  obtain ⟨t,xt⟩ := tx.control (cone_nested X Y) polar
  obtain ⟨R,hr⟩ := peak.2
  let r := R.toNat
  let K := (r:Int)+t
  intro A
  obtain ⟨B,hB⟩ := trap_positive phase cost det (env.localize.slope hd) sf peak block
    (pinpoint env) i A
  let L := max B (max A K)
  refine ⟨L + armBudget p q Y,fun z hit hz => ?_⟩
  obtain ⟨h,hh,le,atZ⟩ := pinpoint env z
  let h' := fun x => h x + -h O
  have held : Held b h' := ⟨hh.plus _,by unfold h'; omega⟩
  have top : Ceiling (Cone X Y) f h' r (m-h O) := by
    intro x hx
    have := hr x (by unfold depth; unfold Cone r at hx; omega)
    have := le x
    unfold h'
    omega
  have xa := xt t (Nat.le_refl _) _ held (held.1.local.slope hd) _ _ top
  apply pull_positive (L:=L) phase det sf cost block xa (by unfold L K; omega) _ hh le
    (by rw [atZ]; exact hit) (by unfold depth at hz; omega) (by unfold L; omega)
  · intro x trap high
    apply Int.le_of_not_gt
    intro larger
    apply hB x _ (by unfold L at high; omega)
    exact trap.congr_below (fun _ h => by unfold Crest at *; omega) (by unfold Crest; omega)
  · intro x hy hx eq
    exact ⟨by unfold Cone; unfold L K at *; omega,by unfold h'; omega⟩

#print axioms upper_positive

end Arena.Pinned
