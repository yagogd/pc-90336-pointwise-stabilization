import Arena.PointCatalogZone
import Arena.PointInnerTest
import Arena.AltTraceCodePR
import Arena.FiniteFinalEffective

/-! Mask and eligibility are Presburger-definable even for incorrect
candidate data. The base need not have the announced period. -/
namespace Arena.Alt.Trace
open Arena.Finite Arena.Presburger

variable {α : Type} [Primcodable α] {ns : α → List Site} {P Q D A : α → Nat}
  {rs : α → Rays} {bits : α → Region} {w : α → Table}

theorem mask_zone (hn : Primrec ns) (hp : Primrec P) (hq : Primrec Q)
    (hd : Primrec D) (ha : Primrec A) (hr : Primrec rs)
    (pp : ∀ z, 0 < P z) (pq : ∀ z, 0 < Q z)
    (hb : Zone (fun z x => bits z x = true)) (ht : Primrec w) :
    Zone (fun z x => mask (ns z) (P z) (Q z) (D z) (A z) (rs z) (bits z) (w z) x = true) := by
  have x := Place.current (α:=α)
  have h := period_pr hp hq hr
  have pos := fun z => period_pos (pp z) (pq z) (rs z)
  have dep := depth_pr.comp hd ha
  have names' := names_pr hn hr
  have f := x.field names' h h dep pos pos (atlasRead_pr names' h h dep ht)
    (fun z => uniform_read _ _ _ _ (w z))
  refine (hb.or ((x.inLanes hr ha).and ((Term.const 0).lt f))).congr ?_
  intro z ρ
  simp only [mask,Bool.or_eq_true,Bool.and_eq_true,lanes_iff,decide_eq_true_eq]
  exact or_congr Iff.rfl (and_congr Iff.rfl (by omega))

end Arena.Alt.Trace

namespace Arena.Pinned
open Arena.Finite Arena.Presburger

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1500000

variable {α : Type} [Primcodable α] {b a : α → Field} {p q k P Q D W N A r B : α → Nat}
  {xs : α → Table} {ns V ms : α → List Site} {t : α → ShapeCode}
  {cs : α → List Alt.Trace.RayCode} {cl : α → SelectionCode} {w : α → Table} {c : α → RejectCode}

theorem innerCase_pr (hb : Primrec₂ b) (hp : Primrec p) (hq : Primrec q)
    (hx : Primrec xs) (ha : Primrec₂ a) (hv : Primrec V) (hk : Primrec k)
    (ht : Primrec t) (hN : Primrec N) (hc : Primrec cs) (hA : Primrec A)
    (hn : Primrec ns) (hP : Primrec P) (hQ : Primrec Q) (hD : Primrec D) (hW : Primrec W)
    (hm : Primrec ms) (hr : Primrec r) (hB : Primrec B) (hcl : Primrec cl)
    (hw : Primrec w) (hcode : Primrec c)
    (pp : ∀ z, 0 < p z) (pq : ∀ z, 0 < q z)
    (pP : ∀ z, 0 < P z) (pQ : ∀ z, 0 < Q z) (pW : ∀ z, 0 < W z) :
    Primrec (fun z => innerCase (b z) (p z) (q z) (xs z) (a z) (V z) (k z) (t z)
      (N z) (cs z) (A z) (ns z) (P z) (Q z) (D z) (W z) (ms z) (r z) (B z)
      (cl z) (w z) (c z)) := by
  classical
  have hh := shapeRead_pr hv hk ht
  have height : Height (fun z => shapeRead (V z) (k z) (t z)) := Place.current.shapeRead hv hk ht
  have rs := Alt.Trace.rays_pr hp hq hc
  have first := plainBase_pr hp hq hh hcl
  have base := plainBase_zone hp hq pp pq height hcl
  have cand := Alt.Trace.mask_pr hn hP hQ hD hA rs first hw
  have mask := Alt.Trace.mask_zone hn hP hQ hD hA rs pP pQ base hw
  have test := Alt.Trace.tryMatch_pr hb hp hq hc hB hn hv hP hQ hD hA hh first cand
  have fit := wallFits_pr hp hq pp pq hn hW hD hN pW height mask hcl
  have U := Primrec.nat_mul.comp hW (Alt.Trace.period_pr hP hQ rs)
  have bits := totalBits_pr hp hq hn hW hD hN cand hcl
  have last := finalTest_pr hb hp hq hx ha hv hk ht (Alt.Trace.names_pr hn rs) U U
    (Alt.Trace.depth_pr.comp hD hA) bits hm hr hcode
  exact Primrec.or.comp (Primrec.or.comp (Primrec.not.comp test) (Primrec.not.comp fit.decide)) last

#print axioms innerCase_pr
end Arena.Pinned
