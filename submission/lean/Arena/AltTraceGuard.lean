import Arena.AltTraceGlue
import Arena.AltAxis

/-! A nonpositive collar suffices. Any later positive excess reaches
an integer maximum, whose contacts form a fort in a finite strip. -/
namespace Arena.Alt.Trace
open Arena.Point Arena.Slope

variable {b c : Field} {a h : Signed} {p q r : Nat} {t v X Y : Site} {hi : Bool} {f : Face}

def Guard (b : Field) (a : Signed) (X Y : Site) (r w : Nat) : Prop :=
  ∀ h, Physical b h → Cyl X h →
    (∀ x, (r:Int) ≤ projection Y x → projection Y x ≤ (r:Int)+w → h x ≤ a x) →
    ∀ x, (r:Int) ≤ projection Y x → h x ≤ a x

theorem upper_guard (phase : PhaseData b c p q a) (rec' : Recurrent c)
    (low : Lower (Side Y) a) (growth : Coercive (Side Y) a Y)
    (ny : Y ≠ O) (no : ¬FullFront c Y) (phys : Physical b h)
    (same : ∀ x, (r:Int) ≤ projection Y x → projection Y x ≤ (r:Int)+radius Y → h x ≤ a x) :
    ∀ x, (r:Int) ≤ projection Y x → h x ≤ a x := by
  intro x hx
  apply Int.le_of_not_gt
  intro bad
  obtain ⟨B,hB⟩ := low
  obtain ⟨K,hK⟩ := phys.2
  obtain ⟨z,hz,top⟩ := intMax (Side Y r) (fun y => h y-a y) x hx
    (K+B) (by intro y hy; have := hB y (by unfold Side at *; omega); have := hK y; omega)
  let V := h z - a z
  let P := Contact (Side Y) a h r V
  have pos : 0 < V := by
    have := top x hx
    unfold V; omega
  have pay : Supported c P := quota_supported (by
    intro y hy
    apply phase.side_quota phys.1 (V:=V) top y hy
    apply Int.le_of_not_gt
    intro far
    have := same y hy.1 (by omega)
    have h := hy.2
    omega)
  have bd : Point.Capped P Y := by
    obtain ⟨M,hm⟩ := growth (K-V)
    refine ⟨M,?_⟩
    intro y hy
    have hy' := hy.1
    unfold Side at hy'
    exact hm y ⟨by unfold Side; omega,by have := hK y; have := hy.2; omega⟩
  exact no (strip_front phase.stable rec' phase.per phase.hp phase.hq ny pay
    ⟨z,hz,rfl⟩ ⟨r,fun _ e => e.1⟩ bd)

end Arena.Alt.Trace
