import Arena.PointCatalogEffective

/-! Evaluation of a finite union of masks as a Presburger formula. -/
namespace Arena.Pinned

open Arena.Finite Arena.Presburger

variable {α : Type} [Primcodable α] {p q W D N : α → Nat} {ns : α → List Site}
  {bits : α → Region} {H : α → Signed} {cl : α → SelectionCode}

theorem totalBits_zone (hp : Primrec p) (hq : Primrec q)
    (hn : Primrec ns) (hw : Primrec W) (hd : Primrec D) (hN : Primrec N)
    (pw : ∀ z, 0 < W z) (hb : Zone (fun z x => bits z x = true)) (hcl : Primrec cl) :
    Zone (fun z x => totalBits (ns z) (W z) (D z) (N z) (bits z)
      (readSelection (p z) (q z) (cl z)) x = true) := by
  have r : Primrec (fun z : α × (PanelCode × Table) => z.1) := Primrec.fst
  have e := readPanel_pr (hp.comp r) (hq.comp r) (Primrec.fst.comp Primrec.snd)
  have f := wallBit_zone (hn.comp r) (hw.comp r) (hd.comp r) (hN.comp r) e
    (Primrec.snd.comp Primrec.snd) (fun z => pw z.1)
  have ok := (Rel.param (Primrec.eq.comp e.wall (Primrec.const true))).and f
  refine (hb.or (ok.listAny hcl)).congr ?_
  intro z ρ
  simp only [totalBits,walls,readSelection,List.any_filter,List.any_map,Function.comp_def,
    Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true]

theorem plainBase_zone (hp : Primrec p) (hq : Primrec q)
    (pp : ∀ z, 0 < p z) (pq : ∀ z, 0 < q z) (hH : Height H) (hcl : Primrec cl) :
    Zone (fun z x => Alt.Trace.base (H z)
      (plainList (readSelection (p z) (q z) (cl z))) x = true) := by
  have r : Primrec (fun z : α × (PanelCode × Table) => z.1) := Primrec.fst
  have e := readPanel_pr (hp.comp r) (hq.comp r) (Primrec.fst.comp Primrec.snd)
  have hf := readPanel_height (hp.comp r) (hq.comp r) (fun z => pp z.1) (fun z => pq z.1)
    (Primrec.fst.comp Primrec.snd)
  have eq := (hH.comp r).eq (hf.add (Term.param e.m))
  have ok := (Rel.param (Primrec.eq.comp (Primrec.not.comp e.wall) (Primrec.const true))).and eq
  refine (ok.listAny hcl).congr ?_
  intro z ρ
  simp only [Alt.Trace.base,plainList,readSelection,List.any_filter,List.any_map,
    Function.comp_def,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq]

theorem wallFits_pr (hp : Primrec p) (hq : Primrec q)
    (pp : ∀ z, 0 < p z) (pq : ∀ z, 0 < q z)
    (hn : Primrec ns) (hw : Primrec W) (hd : Primrec D) (hN : Primrec N)
    (pw : ∀ z, 0 < W z) (hH : Height H) (hb : Zone (fun z x => bits z x = true))
    (hcl : Primrec cl) :
    PrimrecPred (fun z => ∀ a ∈ walls (readSelection (p z) (q z) (cl z)),
      Fits (H z) (bits z) a.1 (wallBit (ns z) (W z) (D z) (N z) a.1 a.2)) := by
  have r : Primrec (fun z : α × (PanelCode × Table) => z.1) := Primrec.fst
  have e := readPanel_pr (hp.comp r) (hq.comp r) (Primrec.fst.comp Primrec.snd)
  have hf := readPanel_height (hp.comp r) (hq.comp r) (fun z => pp z.1) (fun z => pq z.1)
    (Primrec.fst.comp Primrec.snd)
  have f := wallBit_zone (hn.comp r) (hw.comp r) (hd.comp r) (hN.comp r) e
    (Primrec.snd.comp Primrec.snd) (fun z => pw z.1)
  have fit := fits_pr (hH.comp r) (hb.comp r) e hf f
  have ok := (Rel.param (Primrec.eq.comp e.wall (Primrec.const true))).imp (Rel.param fit)
  refine (ok.listAll hcl).primrec.of_eq ?_
  intro z
  simp only [walls,readSelection,List.mem_filter,and_imp,List.forall_mem_map]

#print axioms wallFits_pr
#print axioms totalBits_zone
#print axioms plainBase_zone
end Arena.Pinned
