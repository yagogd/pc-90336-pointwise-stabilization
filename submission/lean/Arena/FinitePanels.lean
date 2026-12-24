import Arena.FinitePanelTest
import Arena.FiniteCoverEffective

/-! A common finite collection of witnesses for an arbitrary list of
panels. The codes of repeated or identical panels need not be unique. -/

namespace Arena.Finite

open Pinned Slope

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1000000

theorem readPanels_surjective {p q : Nat} {L : List Panel} (hp : 0 < p) (hq : 0 < q)
    (af : ∀ e ∈ L, Affine p q e.v e.f) :
    ∃ es : List PanelCode, es.map (readPanel p q) = L := by
  induction L with
  | nil => exact ⟨[],rfl⟩
  | cons e L ih =>
    obtain ⟨w,hw⟩ := readPanel_surjective hp hq (af e (.head _))
    obtain ⟨ws,hws⟩ := ih (fun u hu => af u (.tail _ hu))
    exact ⟨w::ws,by rw [List.map_cons,hw,hws]⟩

noncomputable def panelsTest (b : Field) (p q : Nat) (xs : Table) (V : List Site)
    (k : Nat) (t : ShapeCode) (N : Nat) (es : List PanelCode) (ws : List PanelWitness) : Bool :=
  coverTest es (panelTest b p q xs V k t N) ws

theorem panelsTest_iff {b : Field} {p q k N : Nat} {xs : Table} {V : List Site}
    {t : ShapeCode} {es : List PanelCode} (hp : 0 < p) (hq : 0 < q)
    (per : Axial b p q) (stable : Stable b) (hk : 0 < k) :
    (∀ e ∈ es.map (readPanel p q), PanelCheck b p q xs (shapeRead V k t) N e) ↔
      ∃ ws, panelsTest b p q xs V k t N es ws = true := by
  rw [List.forall_mem_map]
  exact coverTest_iff_of (xs:=es) (test:=panelTest b p q xs V k t N)
    (fun _ _ => panelTest_iff hp hq per stable hk)

variable {α : Type} [Primcodable α] {b : α → Field} {p q k N : α → Nat}
  {xs : α → Table} {V : α → List Site} {t : α → ShapeCode}
  {es : α → List PanelCode} {ws : α → List PanelWitness}

theorem panelsTest_pr (hb : Primrec₂ b) (hp : Primrec p) (hq : Primrec q) (hx : Primrec xs)
    (hv : Primrec V) (hk : Primrec k) (ht : Primrec t) (hN : Primrec N)
    (he : Primrec es) (hw : Primrec ws) :
    Primrec (fun z => panelsTest (b z) (p z) (q z) (xs z) (V z) (k z) (t z)
      (N z) (es z) (ws z)) := by
  have root : Primrec (fun z : (α × PanelCode) × PanelWitness => z.1.1) :=
    Primrec.fst.comp Primrec.fst
  exact coverTest_pr (test:=fun z => panelTest (b z) (p z) (q z) (xs z) (V z) (k z) (t z) (N z))
    he (panelTest_pr (pull hb root) (hp.comp root) (hq.comp root) (hx.comp root)
      (hv.comp root) (hk.comp root) (ht.comp root) (hN.comp root)
      (Primrec.snd.comp Primrec.fst) Primrec.snd) hw

theorem panelPairs_pr (hp : Primrec p) (hq : Primrec q) (he : Primrec es) :
    Primrec (fun z => ((es z).map (readPanel (p z) (q z))).map Panel.pair) := by
  simp only [List.map_map,Function.comp_def]
  apply Primrec.list_map he
  exact (readPanel_pr (hp.comp Primrec.fst) (hq.comp Primrec.fst) Primrec.snd).pair

#print axioms panelsTest_iff
#print axioms panelsTest_pr

end Arena.Finite
