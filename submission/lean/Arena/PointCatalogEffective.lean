import Arena.PointCatalog
import Arena.PointPanelEffective
import Arena.AltTraceJoin

/-! Effective enumeration of decorated sublists and evaluation of the two bit fields. -/
namespace Arena.Pinned

open Arena.Finite Arena.Presburger

variable {α β : Type} [Primcodable α] [Primcodable β]

theorem catalog_pr : Primrec₂ (@catalog α β) := by
  let f := fun (z : List α × List β) (r : α × List (List (α × β))) =>
    r.2.flatMap fun l => l :: z.2.map (fun t => (r.1,t)::l)
  have hf : Primrec₂ f := by
    unfold Primrec₂ f
    apply Primrec.list_flatMap (Primrec.snd.comp Primrec.snd)
    unfold Primrec₂
    apply Primrec.list_cons.comp Primrec.snd
    apply Primrec.list_map (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
    unfold Primrec₂
    exact Primrec.list_cons.comp
      ((Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))).pair Primrec.snd)
      (Primrec.snd.comp Primrec.fst)
  exact Primrec.list_foldr Primrec.fst (Primrec.const [[]]) hf

variable {p q W D N : α → Nat} {ns : α → List Site} {bits : α → Region} {H : α → Signed}
  {cl : α → SelectionCode}

theorem totalBits_pr (hp : Primrec p) (hq : Primrec q)
    (hn : Primrec ns) (hw : Primrec W) (hd : Primrec D) (hN : Primrec N)
    (hb : Primrec₂ bits) (hcl : Primrec cl) :
    Primrec₂ (fun z => totalBits (ns z) (W z) (D z) (N z) (bits z)
      (readSelection (p z) (q z) (cl z))) := by
  unfold Primrec₂ totalBits walls readSelection
  simp only [List.any_filter,List.any_map,Function.comp_def]
  apply Primrec.or.comp hb
  apply Primrec.list_any (hcl.comp Primrec.fst)
  have r : Primrec (fun z : (α × Site) × (PanelCode × Table) => z.1.1) :=
    Primrec.fst.comp Primrec.fst
  have e := readPanel_pr (hp.comp r) (hq.comp r) (Primrec.fst.comp Primrec.snd)
  exact Primrec.and.comp e.wall
    ((wallBit_pr (hn.comp r) (hw.comp r) (hd.comp r) (hN.comp r) e
      (Primrec.snd.comp Primrec.snd)).comp Primrec.id (Primrec.snd.comp Primrec.fst))

theorem plainBase_pr (hp : Primrec p) (hq : Primrec q)
    (hH : Primrec₂ H) (hcl : Primrec cl) :
    Primrec₂ (fun z => Alt.Trace.base (H z) (plainList (readSelection (p z) (q z) (cl z)))) := by
  unfold Primrec₂ Alt.Trace.base plainList readSelection
  simp only [List.any_filter,List.any_map,Function.comp_def]
  apply Primrec.list_any (hcl.comp Primrec.fst)
  have r : Primrec (fun z : (α × Site) × (PanelCode × Table) => z.1.1) :=
    Primrec.fst.comp Primrec.fst
  have e := readPanel_pr (hp.comp r) (hq.comp r) (Primrec.fst.comp Primrec.snd)
  exact Primrec.and.comp (Primrec.not.comp e.wall) (Primrec.eq.comp (Primrec.comp hH Primrec.fst)
    (add_pr.comp (e.f.comp Primrec.id (Primrec.snd.comp Primrec.fst)) e.m)).decide

#print axioms catalog_pr
#print axioms totalBits_pr
#print axioms plainBase_pr
end Arena.Pinned
