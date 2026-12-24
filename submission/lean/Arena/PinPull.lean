import Arena.PinTrap
import Arena.PointSector

/-! Continuation of the contact paths up to an exterior cut. A bound on
the longitudinal coordinate is required only away from the adjacent
ray. In a bounded-width remainder it follows from the excluded front. -/
namespace Arena.Pinned
open Arena.Slope Arena.Point

def ArmTo (P : Site → Prop) (X Y z : Site) (i A : Int) : Prop :=
  ∃ t, Reach (fun w => P w ∧ A ≤ projection Y w) z t ∧ projection X t ≤ i

def Extend (H f : Signed) (m : Int) (X Y : Site) (i : Int) : Prop :=
  ∀ A : Int, ∃ R : Int, ∀ z, H z - f z = m → R ≤ depth X Y z →
    ArmTo (Crest H f m) X Y z i A

def Ends (c : Field) (H f : Signed) (m : Int) (X Y : Site) : Prop :=
  ∀ i : Int, ∃ k, (k = i ∨ FullFront c X) ∧ Extend H f m X Y k

variable {b c a : Field} {xs : List (Site × Nat)} {H g h f : Signed}
  {p q D r : Nat} {X Y x y z u : Site} {i j A k m K L U : Int} {P Q : Site → Prop}
  {dx dy : Bool}

theorem extend_arcs (one : Extend H f m X Y i) (two : Extend H f m Y X j)
    (peak : Peak H f m X Y) : Arcs (Crest H f m) X Y i j := by
  intro M
  obtain ⟨B,hB⟩ := one (M+1)
  obtain ⟨C,hC⟩ := two (M+radius X)
  obtain ⟨z,hz,d⟩ := peak.1 (max B C)
  obtain ⟨s,a,low⟩ := hB z hz (by omega)
  obtain ⟨t,b,low'⟩ := hC z hz (by unfold depth at *; omega)
  refine ⟨s,t,Reach.trans (y:=z) (a.symm.mono ?_) (b.mono ?_),low,low'⟩
  · exact fun _ h => ⟨h.1,.inr (by have := h.2; omega)⟩
  · exact fun _ h => ⟨h.1,.inl h.2⟩

theorem reach_top (hb : Stable c) (per : Axial c p q) (hp : 0 < p) (hq : 0 < q)
    (rec' : Recurrent c) (nx : X ≠ O) (no : ¬FullFront c X)
    (lo : Floored P X) (pay : ∀ x, P x → L ≤ projection Y x → Quota c P x)
    (cap : Capped (fun x => P x ∧ K ≤ projection X x) Y) :
    Capped P Y := by
  obtain ⟨l,hl⟩ := lo
  obtain ⟨v,hv⟩ := cap
  let T (x) := P x ∧ v < projection Y x
  have high : Capped T X :=
    ⟨K,fun x hx => Int.le_of_not_gt (fun e => Int.not_le_of_gt hx.2
      (hv x ⟨hx.1,Int.le_of_lt e⟩))⟩
  have closed (x) (hx : T x) (t : max L (v+radius Y+1) ≤ projection Y x) : Quota c T x := by
    exact (pay _ hx.1 (by omega)).mono (fun y e hy =>
      ⟨hy,by have := projection_step Y e.symm; omega⟩)
  obtain ⟨M,hM⟩ := no_strip_escape hb rec' per hp hq nx no ⟨l,fun x hx => hl _ hx.1⟩
    high _ closed
  refine ⟨max v M,fun x hx => ?_⟩
  by_cases top : v < projection Y x
  · exact Int.le_trans (hM x ⟨hx,top⟩) (Int.le_max_right ..)
  · omega

theorem transverse_bound (hb : Stable c) (per : Axial c p q) (hp : 0 < p) (hq : 0 < q)
    (rec' : Recurrent c) (nx : X ≠ O) (no : ¬FullFront c X)
    (lo : Floored P X) (pay : ∀ x, P x → L ≤ projection Y x → Quota c P x)
    (test : Point.Axis c Q Y X dy K) (inside : ∀ x, P x → K ≤ projection X x → Q x) :
    Capped P Y := by
  cases dy
  · obtain ⟨B,hB⟩ := (test.2 rfl).1
    have cap : Capped P X := by
      refine ⟨max K B,fun x hx => ?_⟩
      by_cases over : K ≤ projection X x
      · have := hB _ (inside _ hx over); omega
      · omega
    exact no_strip_escape hb rec' per hp hq nx no lo cap _ pay
  · exact reach_top hb per hp hq rec' nx no lo pay
      ((test.1 rfl).mono (fun x hx => ⟨inside _ hx.1 hx.2,hx.2⟩))

theorem pull_outer (phase : PhaseData b c p q f) (nx : X ≠ O) (no : ¬FullFront c X)
    (block : ¬ReverseOffer c p q X Y dx)
    (xa : Point.Axis c Q X Y dx K) (ya : Point.Axis c Q Y X dy K)
    (big : K ≤ L) (inc : ∀ x, L ≤ projection Y x → K ≤ projection X x → h x - f x = m → Q x)
    (physical : Good b h) (le : ∀ x, h x ≤ H x) (hit : h z - f z = m)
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
    apply contact_quota phase physical hw.finish.1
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
  have high := transverse_bound phase.stable phase.per phase.hp phase.hq
    (recurrent_of_no_offer phase.per phase.hp phase.hq block) nx no low pay ya cls
  apply block (reverse_offer phase.per phase.hp phase.hq start high low _ pay)
  intro dual
  obtain ⟨B,hB⟩ := xa.1 dual
  refine ⟨max K B,fun w hw => ?_⟩
  by_cases over : K ≤ projection X w
  · have := hB w ⟨cls w hw over,Int.le_trans big (Int.le_trans tall hw.finish.2)⟩
    omega
  · omega

end Arena.Pinned
