import Arena.RunPoint
import Arena.Lupercio

/-! The search does not need a numerical input for the gradient bound.
On the explosive residual class it finds the first impossible one-site
instance, then checks finitely many assignments on the actual source list. -/
namespace Arena.Runtime
open Arena.Finite Arena.Torus Arena.Slope

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 2400000

structure Verifier where
  check : Probe → PolygonNoCode → Bool
  exactTest : ∀ z w, check z w = polygonNoTest z w

namespace Verifier

/-- Share the encoder for the two nested certificate families. -/
local instance rejectionEncoding : Encodable (StripNoCode ⊕ PolygonNoCode) := inferInstance

def rejected (v : Verifier) (z : Probe) (w : StripNoCode ⊕ PolygonNoCode) : Bool :=
  match w with
  | .inl a => stripNoTest z a
  | .inr a => v.check z a

theorem rejected_iff (v : Verifier) {z : Probe} (hz : Eligible z) :
    ¬ Possible z ↔ ∃ w, v.rejected z w = true := by
  obtain ⟨D,d,u⟩ := setting_of_explosive (Nat.succ_pos _) (Nat.succ_pos _)
    (background_axial z.1.1) (background_stable z.1.1) hz.2
  constructor
  · intro no
    by_cases dim : FullDim z
    · obtain ⟨w,ok⟩ := (polygonNoTest_iff z).mp (PolygonNo.complete u dim no)
      refine ⟨.inr w,?_⟩
      change v.check z w = true
      exact (v.exactTest z w).trans ok
    · obtain ⟨w,ok⟩ := hz.strip_complete dim no
      refine ⟨.inl w,?_⟩
      change stripNoTest z w = true
      exact ok
  · rintro ⟨a|a,h⟩
    · change stripNoTest z a = true at h
      exact stripNoTest_sound (z:=z) (w:=a) h
    · change v.check z a = true at h
      exact PolygonNo.sound u ((polygonNoTest_iff z).mpr ⟨a,(v.exactTest z a).symm.trans h⟩)

def pinned (v : Verifier) (z : Probe) (hz : Eligible z) : Bool :=
  race (atlasYes z) (v.rejected z) (atlasYes_iff z) (v.rejected_iff hz)

theorem pinned_iff (v : Verifier) {z : Probe} (hz : Eligible z) :
    v.pinned z hz = true ↔ Possible z :=
  race_iff (atlasYes_iff z) (v.rejected_iff hz)

theorem one_iff (v : Verifier) {a : Input} (ha : ResidualExplosive a) (m : Nat) :
    v.pinned (oneSite a m) ha = false ↔ Explodes (add (background a) O m) := by
  have eq := (v.pinned_iff (z:=oneSite a m) ha).trans (oneSite_iff a m)
  exact Bool.eq_false_iff.trans ((not_congr eq).trans not_not)

theorem hasFailure (v : Verifier) {a : Input} (ha : ResidualExplosive a) :
    ∃ m, v.pinned (oneSite a m) ha = false := by
  obtain ⟨m,_,inf⟩ := ha.2
  exact ⟨m,(v.one_iff ha m).mpr inf⟩

def firstFailure (v : Verifier) (a : Input) (ha : ResidualExplosive a) : Nat :=
  Nat.find (v.hasFailure ha)

theorem gradient (v : Verifier) {a : Input} (ha : ResidualExplosive a) :
    GradientBound (background a) (gradientCost (width a) (height a) (v.firstFailure a ha)) := by
  apply gradient_of_pins (Nat.succ_pos _) (Nat.succ_pos _) (background_axial a)
    (background_stable a)
  intro possible
  let m := v.firstFailure a ha
  have failed : v.pinned (oneSite a m) ha = false := Nat.find_spec (v.hasFailure ha)
  exact (single_pin (background a) m).mp possible ((v.one_iff ha m).mp failed)

def residual (v : Verifier) (z : Query) (hz : ResidualExplosive z.1) : Bool :=
  let D := gradientCost (width z.1) (height z.1) (v.firstFailure z.1 hz)
  (tables (2*(D * sourceRadius z.2)) (sources z.2)).any fun t => v.pinned (z,t) hz

theorem residual_iff (v : Verifier) (z : Query) (hz : ResidualExplosive z.1) :
    v.residual z hz = true ↔ Settles z := by
  unfold residual Settles
  rw [List.any_eq_true,pinTables_iff (v.gradient hz),pinTables,← tables_exact]
  constructor
  · rintro ⟨t,mt,yes⟩
    exact ⟨lookup t,List.mem_map.mpr ⟨t,mt,rfl⟩,(v.pinned_iff (z:=(z,t)) hz).mp yes⟩
  · rintro ⟨a,ma,yes⟩
    obtain ⟨t,mt,rfl⟩ := List.mem_map.mp ma
    exact ⟨t,mt,(v.pinned_iff (z:=(z,t)) hz).mpr yes⟩

#print axioms rejected_iff
#print axioms residual_iff
end Verifier
end Arena.Runtime
