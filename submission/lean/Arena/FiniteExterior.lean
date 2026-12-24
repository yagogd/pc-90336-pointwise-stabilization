import Arena.AltTraceAligned
import Arena.FiniteCoverLow

/-! Common data for all exterior checks. The slope list V is expressed
in physical coordinates. No correctness property of true vertices is
required in the definition. -/

namespace Arena.Finite

open Pinned Slope

structure Setup (b : Field) (p q : Nat) (xs : List (Site × Nat)) (a : Field)
    (V : List Site) (k : Nat) (H : Signed) (N : Nat) (cs : List Alt.Trace.RayCode)
    (A : Nat) (ns : List Site) (P Q D : Nat) (L : List Panel) (ms : List Site) (r : Nat) : Prop where
  nonneg : ∀ x, 0 ≤ H x
  good : Good b H
  ceiling : Capped (sources xs) a H
  fail : ¬ SourcePass b xs a H
  check : ∀ e ∈ L, PanelCheck b p q xs H N e
  align : Alt.Trace.AlignedData ns V P Q D k H N L
  rays : Alt.Trace.checkRays b p q V cs = true
  low : CoverLow H (L.map Panel.pair) N (Alt.Trace.rays p q cs) A
  cover : CoverAll (L.map Panel.pair) N ms r
  big : N ≤ r
  broad : A ≤ r
  basis : ∀ e ∈ L, e.X ∈ ms ∧ e.Y ∈ ms ∧ e.i.natAbs ≤ r ∧ e.j.natAbs ≤ r
  lanes : ∀ s ∈ Alt.Trace.rays p q cs, s.2 ∈ ms ∧ s.2 ≠ O
  pins : ∀ x ∈ sources xs, radius x ≤ r

end Arena.Finite
