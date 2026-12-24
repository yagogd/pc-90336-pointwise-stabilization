import Arena.FiniteFinal
import Arena.FiniteMaskNoEffective
import Arena.FinitePinsTestEffective

namespace Arena.Finite

variable {α : Type} [Primcodable α] {b a : α → Field} {p q k P Q D r : α → Nat}
  {xs : α → Table} {ns ms V : α → List Site} {t : α → ShapeCode}
  {B : α → Region} {w : α → RejectCode}

theorem finalTest_pr (hb : Primrec₂ b) (hp : Primrec p) (hq : Primrec q)
    (hx : Primrec xs) (ha : Primrec₂ a) (hv : Primrec V) (hk : Primrec k)
    (ht : Primrec t) (hn : Primrec ns) (hP : Primrec P) (hQ : Primrec Q)
    (hD : Primrec D) (hB : Primrec₂ B) (hm : Primrec ms) (hr : Primrec r) (hw : Primrec w) :
    Primrec (fun z => finalTest (b z) (p z) (q z) (xs z) (a z) (V z) (k z) (t z)
      (ns z) (P z) (Q z) (D z) (B z) (ms z) (r z) (w z)) := by
  have hh := shapeRead_pr hv hk ht
  have normals := Mask.basis_pr.comp (Primrec.list_append.comp (shapeN_pr.comp hv ht) hn) hm
  have depth := Primrec.succ.comp (Primrec.nat_add.comp (Primrec.nat_add.comp
    (Primrec.nat_add.comp (shapeD_pr.comp hv ht) hD) (sourceRadius_pr.comp hx)) hr)
  exact noChangeTest_pr normals (Primrec.nat_mul.comp (shapeP_pr hp hk ht) hP)
    (Primrec.nat_mul.comp (shapeQ_pr hq hk ht) hQ) depth (res_pr hb hh)
    (saturatedRead_pr hx ha hh) hB (Mask.exceptionsTest_pr hm hr) hm hr hw

#print axioms finalTest_sound
#print axioms finalTest_complete
#print axioms finalTest_pr

end Arena.Finite
