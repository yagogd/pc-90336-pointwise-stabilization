import Arena.FiniteExterior
import Arena.FinitePanels
import Arena.AltTraceAlignedPR
import Arena.AltTraceCodePR

/-! Effective verification of the common exterior data. All checks on
the actual background are finite even before assuming its periodicity.
Only the correctness proof uses that assumption. -/

namespace Arena.Finite

open Pinned Slope Presburger

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1500000

def shapeGoodTest (b : Field) (p q : Nat) (V : List Site) (k : Nat) (t : ShapeCode) : Bool :=
  atlasAll (shapeN V t) (shapeP p k t) (shapeQ q k t) (shapeD V t)
    (fun x => decide (res b (shapeRead V k t) x ≤ 3))

def setupChecks (b : Field) (p q : Nat) (xs : Table) (a : Field)
    (V : List Site) (k : Nat) (t : ShapeCode) (N : Nat) (cs : List Alt.Trace.RayCode)
    (A : Nat) (ns : List Site) (P Q D : Nat) (es : List PanelCode) (ms : List Site)
    (r : Nat) (ws : List PanelWitness) : Prop :=
  let H := shapeRead V k t
  let L := es.map (readPanel p q)
  let rs := Alt.Trace.rays p q cs
  (∀ x, 0 ≤ H x) ∧
  shapeGoodTest b p q V k t = true ∧
  clampTest xs a H = true ∧
  (¬starTest b xs a H = true) ∧
  panelsTest b p q xs V k t N es ws = true ∧
  Alt.Trace.AlignedData ns V P Q D k H N L ∧
  Alt.Trace.checkRays b p q V cs = true ∧
  CoverLow H (L.map Panel.pair) N rs A ∧
  CoverAll (L.map Panel.pair) N ms r ∧
  N ≤ r ∧ A ≤ r ∧
  (∀ e ∈ L, e.X ∈ ms ∧ e.Y ∈ ms ∧ e.i.natAbs ≤ r ∧ e.j.natAbs ≤ r) ∧
  (∀ s ∈ rs, s.2 ∈ ms ∧ s.2 ≠ O) ∧
  (∀ x ∈ sources xs, radius x ≤ r)

open scoped Classical in
noncomputable def setupTest (b : Field) (p q : Nat) (xs : Table) (a : Field)
    (V : List Site) (k : Nat) (t : ShapeCode) (N : Nat) (cs : List Alt.Trace.RayCode)
    (A : Nat) (ns : List Site) (P Q D : Nat) (es : List PanelCode) (ms : List Site)
    (r : Nat) (ws : List PanelWitness) : Bool :=
  decide (setupChecks b p q xs a V k t N cs A ns P Q D es ms r ws)

section

variable {b a : Field} {p q k P Q D N A r : Nat} {xs : Table} {V ns ms : List Site}
  {t : ShapeCode} {es : List PanelCode} {cs : List Alt.Trace.RayCode} {ws : List PanelWitness}

theorem shapeGoodTest_iff (hp : 0 < p) (hq : 0 < q) (per : Axial b p q) (hk : 0 < k) :
    shapeGoodTest b p q V k t = true ↔ Good b (shapeRead V k t) := by
  have inv := (shapeRead_uniform hp hq hk per V t).map (fun v => decide (v ≤ 3))
  rw [shapeGoodTest,uniform_test inv (shapeP_pos hp hk t) (shapeQ_pos hq hk t)]
  simp only [decide_eq_true_eq,good_res_iff]

theorem setupTest_iff (hp : 0 < p) (hq : 0 < q) (per : Axial b p q) (stable : Stable b)
    (hk : 0 < k) :
    Setup b p q xs a V k (shapeRead V k t) N cs A ns P Q D (es.map (readPanel p q)) ms r ↔
      ∃ ws, setupTest b p q xs a V k t N cs A ns P Q D es ms r ws = true := by
  simp only [setupTest,decide_eq_true_eq]
  simp only [setupChecks,shapeGoodTest_iff hp hq per hk,
    clampTest_iff,starTest_iff]
  constructor
  · intro s
    obtain ⟨w,ok⟩ := (panelsTest_iff hp hq per stable hk).mp s.check
    exact ⟨w,s.nonneg,s.good,s.ceiling,s.fail,ok,s.align,s.rays,s.low,s.cover,s.big,s.broad,
      s.basis,s.lanes,s.pins⟩
  · rintro ⟨w,pos,g,c,f,ch,al,rays,lo,all,big,br,basis,lanes,pins⟩
    exact ⟨pos,g,c,f,(panelsTest_iff hp hq per stable hk).mpr ⟨w,ch⟩,al,rays,lo,
      all,big,br,basis,lanes,pins⟩

theorem setupTest_sound (hp : 0 < p) (hq : 0 < q) (per : Axial b p q) (stable : Stable b)
    (hk : 0 < k) (yes : setupTest b p q xs a V k t N cs A ns P Q D es ms r ws = true) :
    Setup b p q xs a V k (shapeRead V k t) N cs A ns P Q D (es.map (readPanel p q)) ms r :=
  (setupTest_iff hp hq per stable hk).mpr ⟨_,yes⟩

end

variable {α : Type} [Primcodable α] {b a : α → Field} {p q k P Q D N A r : α → Nat}
  {xs : α → Table} {V ns ms : α → List Site} {t : α → ShapeCode}
  {es : α → List PanelCode} {cs : α → List Alt.Trace.RayCode} {ws : α → List PanelWitness}

theorem shapeGoodTest_pr (hb : Primrec₂ b) (hp : Primrec p) (hq : Primrec q)
    (hv : Primrec V) (hk : Primrec k) (ht : Primrec t) :
    Primrec (fun z => shapeGoodTest (b z) (p z) (q z) (V z) (k z) (t z)) :=
  atlasAll_pr (shapeN_pr.comp hv ht) (shapeP_pr hp hk ht) (shapeQ_pr hq hk ht)
    (shapeD_pr.comp hv ht) (le_pr.comp (res_pr hb (shapeRead_pr hv hk ht)) (Primrec.const 3)).decide

theorem setupBasis_pr (hp : Primrec p) (hq : Primrec q) (he : Primrec es)
    (hm : Primrec ms) (hr : Primrec r) :
    PrimrecPred (fun z => ∀ e ∈ (es z).map (readPanel (p z) (q z)),
      e.X ∈ ms z ∧ e.Y ∈ ms z ∧ e.i.natAbs ≤ r z ∧ e.j.natAbs ≤ r z) := by
  have root : Primrec (fun z : α × PanelCode => z.1) := Primrec.fst
  have a := readPanel_pr (hp.comp root) (hq.comp root) Primrec.snd
  have test := (mem_pr.comp a.X (hm.comp root)).and ((mem_pr.comp a.Y (hm.comp root)).and
    ((Primrec.nat_le.comp (abs_pr.comp a.i) (hr.comp root)).and
      (Primrec.nat_le.comp (abs_pr.comp a.j) (hr.comp root))))
  exact ((Rel.param test).listAll he).primrec.of_eq (by intro z; simp only [List.forall_mem_map])

theorem setupTest_pr (hb : Primrec₂ b) (hp : Primrec p) (hq : Primrec q)
    (pp : ∀ z, 0 < p z) (pq : ∀ z, 0 < q z) (hx : Primrec xs) (ha : Primrec₂ a)
    (hv : Primrec V) (hk : Primrec k) (ht : Primrec t) (hN : Primrec N)
    (hc : Primrec cs) (hA : Primrec A) (hn : Primrec ns)
    (hP : Primrec P) (hQ : Primrec Q) (hD : Primrec D) (he : Primrec es)
    (hm : Primrec ms) (hr : Primrec r) (hw : Primrec ws) :
    Primrec (fun z => setupTest (b z) (p z) (q z) (xs z) (a z) (V z) (k z) (t z) (N z)
      (cs z) (A z) (ns z) (P z) (Q z) (D z) (es z) (ms z) (r z) (ws z)) := by
  classical
  have hh := shapeRead_pr hv hk ht
  have pairs := panelPairs_pr hp hq he
  have rays := Alt.Trace.rays_pr hp hq hc
  have pos : PrimrecPred (fun z => ∀ x, 0 ≤ shapeRead (V z) (k z) (t z) x) := by
    apply allSites
    exact (Term.const 0).le (Place.current.shapeRead hv hk ht)
  have lane : PrimrecPred (fun z : α × Site × Site => z.2.2 ∈ ms z.1 ∧ z.2.2 ≠ O) :=
    (mem_pr.comp (Primrec.snd.comp Primrec.snd) (hm.comp Primrec.fst)).and
      (Primrec.eq.comp (Primrec.snd.comp Primrec.snd) (Primrec.const O)).not
  have pins : PrimrecPred (fun z : α × Site => radius z.2 ≤ r z.1) :=
    Primrec.nat_le.comp (radius_pr.comp Primrec.snd) (hr.comp Primrec.fst)
  unfold setupTest
  apply PrimrecPred.decide
  refine pos.and ?_
  refine (Primrec.eq.comp (shapeGoodTest_pr hb hp hq hv hk ht) (Primrec.const true)).and ?_
  refine (Primrec.eq.comp (clampTest_pr hx ha hh) (Primrec.const true)).and ?_
  refine (Primrec.eq.comp (starTest_pr hb hx ha hh) (Primrec.const true)).not.and ?_
  refine (Primrec.eq.comp (panelsTest_pr hb hp hq hx hv hk ht hN he hw) (Primrec.const true)).and ?_
  refine (Alt.Trace.aligned_pr hp hq pp pq hn hv hP hQ hD hk ht hN he).and ?_
  refine (Primrec.eq.comp (Alt.Trace.checkRays_pr hb hp hq hv hc) (Primrec.const true)).and ?_
  refine (coverLow_pr hv hk ht pairs hN rays hA).and ?_
  refine (coverAll_pr pairs hN hm hr).and ?_
  refine (Primrec.nat_le.comp hN hr).and ((Primrec.nat_le.comp hA hr).and ?_)
  exact (setupBasis_pr hp hq he hm hr).and (((Rel.param lane).listAll rays).primrec.and
    ((Rel.param pins).listAll (sources_pr.comp hx)).primrec)

#print axioms setupTest_iff
#print axioms setupTest_pr

end Arena.Finite
