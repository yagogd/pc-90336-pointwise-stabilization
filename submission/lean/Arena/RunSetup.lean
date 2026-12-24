import Arena.RunAlign
import Arena.RunCover
import Arena.RunPanel
import Arena.FiniteExteriorTest

/-! Exact executable version of the exterior predicate. Check the
inexpensive arithmetic and source restrictions before the geometric
clauses. The redundant depth inequality enables an early exit. -/
namespace Arena.Runtime
open Arena.Finite Arena.Pinned Arena.Alt

def setupTest (b : Field) {p q : Nat} (hp : 0 < p) (hq : 0 < q) (xs : Table) (a : Field)
    (V : List Site) (k : Nat) (t : ShapeCode) (N : Nat) (cs : List Trace.RayCode)
    (A : Nat) (ns : List Site) (P Q D : Nat) (es : List PanelCode) (ms : List Site)
    (r : Nat) (ws : List PanelWitness) : Bool :=
  let H := shapeRead V k t
  let L := es.map (readPanel p q)
  let rs := Trace.rays p q cs
  decide (N < D) && decide (N ≤ r) && decide (A ≤ r) &&
    (sources xs).all (fun x => decide (radius x ≤ r)) &&
    L.all (fun e => decide (e.X ∈ ms ∧ e.Y ∈ ms ∧ e.i.natAbs ≤ r ∧ e.j.natAbs ≤ r)) &&
    rs.all (fun s => decide (s.2 ∈ ms ∧ s.2 ≠ O)) &&
    clampTest xs a H && !(starTest b xs a H) &&
    panelsTest b p q xs V k t N es ws &&
    Trace.checkRays b p q V cs &&
    shapeGoodTest b p q V k t &&
    @decide (∀ x, 0 ≤ H x) (allSites ((Term.const 0).le (Place.current.shapeRead V k t))) &&
    @decide _ (aligned hp hq ns V P Q D k t N es) &&
    @decide _ (coverAll (L.map Panel.pair) N ms r) &&
    @decide _ (coverLow (H:=H) (Place.current.shapeRead V k t) (L.map Panel.pair) N rs A)

theorem setupTest_eq (b : Field) {p q : Nat} (hp : 0 < p) (hq : 0 < q) (xs : Table) (a : Field)
    (V : List Site) (k : Nat) (t : ShapeCode) (N : Nat) (cs : List Trace.RayCode)
    (A : Nat) (ns : List Site) (P Q D : Nat) (es : List PanelCode) (ms : List Site)
    (r : Nat) (ws : List PanelWitness) :
    setupTest b hp hq xs a V k t N cs A ns P Q D es ms r ws =
    Finite.setupTest b p q xs a V k t N cs A ns P Q D es ms r ws := by
  classical
  apply Bool.eq_iff_iff.mpr
  rw [Finite.setupTest,decide_eq_true_eq]
  simp only [setupTest,setupChecks,panelsTest_eq,Bool.and_eq_true,
    Bool.not_eq_true',Bool.eq_false_iff,ne_eq,List.all_eq_true,decide_eq_true_eq,and_assoc]
  constructor
  · rintro ⟨_,big,broad,pins,basis,lane,cap,fail,test,rays,good,pos,uniform,all,low⟩
    exact ⟨pos,good,cap,fail,test,uniform,rays,low,all,big,broad,basis,lane,pins⟩
  · rintro ⟨pos,good,cap,fail,test,uniform,rays,low,all,big,broad,basis,lane,pins⟩
    exact ⟨uniform.2.2.1,big,broad,pins,basis,lane,cap,fail,test,rays,good,pos,uniform,all,low⟩

#print axioms setupTest_eq
end Arena.Runtime
