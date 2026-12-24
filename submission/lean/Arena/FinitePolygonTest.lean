import Arena.FinitePolygon
import Arena.FiniteExteriorTest
import Arena.PointInnerTest
import Arena.AltTraceFlatPR

/-! The polygon branch uses positive periods encoded by successors.
All geometry, including the list of slopes, is supplied by the witness. -/

namespace Arena.Finite

open Pinned

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1500000

abbrev PolygonData :=
  ((List Site × ShapeCode) × (Nat × List Alt.Trace.RayCode × Nat)) ×
  ((List Site × Nat × Nat × Nat) × (List PanelCode × List Site × Nat × Nat))

abbrev PolygonNoCode := PolygonData × List PanelWitness × Site × List RejectCode

def gateTest (b : Field) (p q : Nat) (cs : List Alt.Trace.RayCode) (es : List PanelCode)
    (i : Site) : Bool :=
  (decide (cs = []) && es.all fun e => !(readPanel p q e).wall) || Alt.Trace.flatTest b p q i

noncomputable def polygonReject (b : Field) (p q : Nat) (xs : Table) (a : Field)
    (w : PolygonNoCode) : Bool :=
  let V := w.1.1.1.1
  let t := w.1.1.1.2
  let N := w.1.1.2.1
  let cs := w.1.1.2.2.1
  let A := w.1.1.2.2.2
  let ns := w.1.2.1.1
  let P := w.1.2.1.2.1+1
  let Q := w.1.2.1.2.2.1+1
  let D := w.1.2.1.2.2.2
  let es := w.1.2.2.1
  let ms := w.1.2.2.2.1
  let r := w.1.2.2.2.2.1
  let B := w.1.2.2.2.2.2
  setupTest b p q xs a V (p*q) t N cs A ns P Q D es ms r w.2.1 &&
    (gateTest b p q cs es w.2.2.1 &&
      innerTest b p q xs a V (p*q) t N cs A ns P Q D es ms r B w.2.2.2)

noncomputable def polygonNoTest (z : Probe) (w : PolygonNoCode) : Bool :=
  polygonReject (background z.1.1) (width z.1.1) (height z.1.1) z.1.2 (lookup z.2) w

theorem gateTest_iff {b : Field} {p q : Nat} {cs : List Alt.Trace.RayCode}
    {es : List PanelCode} :
    Gate b p q cs (es.map (readPanel p q)) ↔ ∃ i, gateTest b p q cs es i = true := by
  simp only [Gate,List.forall_mem_map,gateTest,Bool.or_eq_true,Bool.and_eq_true,
    decide_eq_true_eq,List.all_eq_true,Bool.not_eq_true']
  constructor
  · rintro (h|⟨i,h⟩)
    · exact ⟨O,.inl h⟩
    · exact ⟨i,.inr h⟩
  · rintro ⟨i,h|h⟩
    · exact .inl h
    · exact .inr ⟨i,h⟩

theorem polygonReject_iff {b a : Field} {p q : Nat} {xs : Table}
    (hp : 0 < p) (hq : 0 < q) (per : Axial b p q) (stable : Stable b) :
    PolygonNo b p q xs a ↔ ∃ w, polygonReject b p q xs a w = true := by
  have hk := Nat.mul_pos hp hq
  constructor
  · rintro ⟨V,t,N,cs,A,ns,P,Q,D,L,ms,r,B,s,g,u⟩
    obtain ⟨es,rfl⟩ := readPanels_surjective hp hq (L:=L) (fun e he => (s.check e he).2.1)
    obtain ⟨ws,ok⟩ := (setupTest_iff hp hq per stable hk).mp s
    obtain ⟨i,test⟩ := gateTest_iff.mp g
    obtain ⟨zs,good⟩ := innerTest_iff.mp u
    refine ⟨(( ((V,t),(N,cs,A)), ((ns,P-1,Q-1,D),(es,ms,r,B)) ),ws,i,zs),?_⟩
    simp only [polygonReject,Nat.sub_add_cancel s.align.1,Nat.sub_add_cancel s.align.2.1,
      ok,test,good,Bool.true_and]
  · rintro ⟨⟨⟨⟨⟨V,t⟩,N,cs,A⟩,⟨ns,P,Q,D⟩,es,ms,r,B⟩,ws,i,zs⟩,ok⟩
    simp only [polygonReject,Bool.and_eq_true] at ok
    exact ⟨V,t,N,cs,A,ns,P+1,Q+1,D,es.map (readPanel p q),ms,r,B,
      setupTest_sound hp hq per stable hk ok.1,gateTest_iff.mpr ⟨i,ok.2.1⟩,
      innerTest_iff.mpr ⟨zs,ok.2.2⟩⟩

theorem polygonNoTest_iff (z : Probe) :
    PolygonNo (background z.1.1) (width z.1.1) (height z.1.1) z.1.2 (lookup z.2) ↔
      ∃ w, polygonNoTest z w = true :=
  polygonReject_iff (Nat.succ_pos _) (Nat.succ_pos _) (background_axial z.1.1)
    (background_stable z.1.1)

theorem gateTest_pr {α : Type} [Primcodable α] {b : α → Field} {p q : α → Nat}
    {cs : α → List Alt.Trace.RayCode} {es : α → List PanelCode} {i : α → Site}
    (hb : Primrec₂ b) (hp : Primrec p) (hq : Primrec q) (hc : Primrec cs)
    (he : Primrec es) (hi : Primrec i) :
    Primrec (fun z => gateTest (b z) (p z) (q z) (cs z) (es z) (i z)) := by
  unfold gateTest
  refine Primrec.or.comp (Primrec.and.comp (Primrec.eq.comp hc (Primrec.const [])).decide ?_)
    (Alt.Trace.flatTest_pr hb hp hq hi)
  apply Primrec.list_all he
  exact Primrec.not.comp (readPanel_pr (hp.comp Primrec.fst) (hq.comp Primrec.fst) Primrec.snd).wall

#print axioms polygonNoTest_iff
#print axioms gateTest_pr

end Arena.Finite
