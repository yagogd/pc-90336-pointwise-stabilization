import Arena.FinitePanelPR

/-! Full panel semidecision. The only unbounded search left here is over
the finite witness tuple. Every fixed-witness predicate, including its
universal geometric clauses, has a primitive-recursive decision proof. -/

namespace Arena.Finite

open Pinned Point Slope Presburger

set_option synthInstance.maxSize 512
set_option maxHeartbeats 1000000

variable {α : Type} [Primcodable α] {b : α → Field} {p q k N : α → Nat}
  {xs : α → Table} {H : α → Signed} {e : α → Panel} {w : α → PanelWitness}
  {V : α → List Site} {t : α → ShapeCode} {u : α → PanelCode}

namespace PanelVerify

theorem checks_pr (hb : Primrec₂ b) (hp : Primrec p) (hq : Primrec q)
    (hx : Primrec xs) (hh : Height H) (hN : Primrec N) (he : PanelPR e)
    (hf : Height (fun z => (e z).f)) (hw : Primrec w) :
    PrimrecPred (fun z => checks (b z) (p z) (q z) (xs z) (H z) (N z) (e z) (w z)) := by
  have hc := asField_pr hb he.f
  have hM := Primrec.fst.comp (Primrec.fst.comp hw)
  have tail := Primrec.snd.comp (Primrec.fst.comp hw)
  have hL := Primrec.fst.comp tail
  have hR := Primrec.fst.comp (Primrec.snd.comp tail)
  have hn := Primrec.snd.comp (Primrec.snd.comp tail)
  have hpw := Primrec.fst.comp (Primrec.snd.comp hw)
  have hww := Primrec.snd.comp (Primrec.snd.comp hw)
  have det := (Primrec.eq.comp (determinant_pr.comp he.X he.Y) (Primrec.const 0)).not
  have ins := inside_pr hh hf (add_pr.comp he.m (Primrec.const 1)) he.X he.Y he.i he.j
  have ex := Primrec.eq.comp (exactCheck_pr hb hp hq he.f) (Primrec.const true)
  have st := Primrec.eq.comp (stableTest_pr hc hp hq) (Primrec.const true)
  have bounded : PrimrecPred (fun z : α × Site =>
      projection (e z.1).X z.2 ≤ (w z.1).1.1 ∧ projection (e z.1).Y z.2 ≤ (w z.1).1.1) :=
    (le_pr.comp (projection_pr.comp (he.X.comp Primrec.fst) Primrec.snd) (hM.comp Primrec.fst)).and
      (le_pr.comp (projection_pr.comp (he.Y.comp Primrec.fst) Primrec.snd) (hM.comp Primrec.fst))
  have pins : PrimrecPred (fun z => ∀ x ∈ sources (xs z),
      projection (e z).X x ≤ (w z).1.1 ∧ projection (e z).Y x ≤ (w z).1.1) :=
    ((Rel.param bounded).listAll (sources_pr.comp hx)).primrec
  have cover : PrimrecPred (fun z => ∀ x, Cone (e z).X (e z).Y (w z).1.2.2.1 x →
      H z x = (e z).f x + (e z).m) := by
    apply allSites
    exact (Place.current.cone he.X he.Y hR).imp (hh.eq (hf.add (Term.param he.m)))
  have a := add_pr.comp hM (cast_pr.comp (radius_pr.comp he.X))
  have wide := le_pr.comp (add_pr.comp (add_pr.comp a (cast_pr.comp (radius_pr.comp he.Y)))
    (Primrec.const 1)) hL
  have cross := crossStep_pr hh hf he.m he.Y he.X he.j a hL hn
  have branch' := cond_pr he.wall (wall_pr hb hc hp hq hh hN he hf hM hL hR hww)
    (plain_pr hc hp hq hh hN he hf hM hL hR hpw)
  exact det.and (ins.and (ex.and (st.and (pins.and (cover.and (wide.and (cross.and branch')))))))

end PanelVerify

open scoped Classical in
/-- At a zero period only the affine table reader is totalized. For
positive periods this is exactly the original decoder. -/
noncomputable def panelTest (b : Field) (p q : Nat) (xs : Table) (V : List Site)
    (k : Nat) (t : ShapeCode) (N : Nat) (u : PanelCode) (w : PanelWitness) : Bool :=
  decide (PanelVerify.checks b p q xs (shapeRead V k t) N (readPanel (p.pred+1) (q.pred+1) u) w)

theorem panelTest_iff {b : Field} {p q k N : Nat} {xs : Table} {V : List Site}
    {t : ShapeCode} {u : PanelCode} (hp : 0 < p) (hq : 0 < q)
    (per : Axial b p q) (_stable : Stable b) (_hk : 0 < k) :
    PanelCheck b p q xs (shapeRead V k t) N (readPanel p q u) ↔
      ∃ w, panelTest b p q xs V k t N u w = true := by
  simp only [panelTest,decide_eq_true_eq,show p.pred+1 = p from Nat.succ_pred_eq_of_pos hp,
    show q.pred+1 = q from Nat.succ_pred_eq_of_pos hq]
  exact PanelVerify.checks_iff hp hq per (readPanel_affine hp hq u)

theorem panelTest_pr (hb : Primrec₂ b) (hp : Primrec p) (hq : Primrec q) (hx : Primrec xs)
    (hv : Primrec V) (hk : Primrec k) (ht : Primrec t) (hN : Primrec N)
    (hu : Primrec u) (hw : Primrec w) :
    Primrec (fun z => panelTest (b z) (p z) (q z) (xs z) (V z) (k z) (t z) (N z) (u z) (w z)) := by
  classical
  have hp' := Primrec.succ.comp (Primrec.pred.comp hp)
  have hq' := Primrec.succ.comp (Primrec.pred.comp hq)
  have hh : Height (fun z => shapeRead (V z) (k z) (t z)) := Place.current.shapeRead hv hk ht
  have he := readPanel_pr hp' hq' hu
  have hf := readPanel_height hp' hq' (fun _ => Nat.succ_pos _) (fun _ => Nat.succ_pos _) hu
  exact (PanelVerify.checks_pr hb hp hq hx hh hN he hf hw).decide

#print axioms readPanel_surjective
#print axioms panelTest_iff
#print axioms panelTest_pr

end Arena.Finite
