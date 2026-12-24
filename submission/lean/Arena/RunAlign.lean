import Arena.RunUniform
import Arena.RunShape

/-! Quantified signature checks on the actual finite input table. -/
namespace Arena.Runtime
open Arena.Finite Arena.Pinned Arena.Alt

def aligned {p q : Nat} (hp : 0 < p) (hq : 0 < q)
    (ns V : List Site) (P Q D k : Nat) (t : ShapeCode) (N : Nat) (es : List PanelCode) :
    Decidable (Trace.AlignedData ns V P Q D k (shapeRead V k t) N (es.map (readPanel p q))) := by
  let H := shapeRead V k t
  let hh : Height H := Place.current.shapeRead V k t
  letI : Decidable (Trace.ShapeData ns V P Q D k H) :=
    uniformHeight ns P Q D (hh.sub (Place.current.plane V k))
  letI : Decidable (∀ e ∈ es.map (readPanel p q), panelData ns P Q D H e) := by
    refine transfer (each es (P:=fun u => panelData ns P Q D H (readPanel p q u))
      (fun u => panelDataDec ns P Q D hh _ (readPanel_height hp hq u))) ?_
    simp only [List.forall_mem_map]
  change Decidable (0 < P ∧ 0 < Q ∧ N < D ∧ Trace.ShapeData ns V P Q D k H ∧
    ∀ e ∈ es.map (readPanel p q), panelData ns P Q D H e)
  infer_instance

#print axioms aligned
end Arena.Runtime
