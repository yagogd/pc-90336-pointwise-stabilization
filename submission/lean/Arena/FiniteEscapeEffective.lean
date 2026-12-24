import Arena.FiniteEscape
import Arena.FiniteMaskEffective
import Arena.FinitePumpEffective

namespace Arena.Finite

variable {α : Type} [Primcodable α] {b : α → Field} {p q B : α → Nat} {X Y : α → Site}

namespace StripEscape

theorem inside_pr (hX : Primrec X) (hY : Primrec Y) (hB : Primrec B) :
    Primrec₂ (fun z => inside (X z) (Y z) (B z)) := by
  have x := projection_pr.comp (hX.comp (show Primrec (fun z : α × Site => z.1) from Primrec.fst)) Primrec.snd
  have y := projection_pr.comp (hY.comp (show Primrec (fun z : α × Site => z.1) from Primrec.fst)) Primrec.snd
  exact ((le_pr.comp (neg_pr.comp (cast_pr.comp (hB.comp Primrec.fst))) x).and
    (Primrec.nat_le.comp (abs_pr.comp y) (hB.comp Primrec.fst))).decide

theorem test_pr (hb : Primrec₂ b) (hp : Primrec p) (hq : Primrec q)
    (hX : Primrec X) (hY : Primrec Y) (hB : Primrec B) :
    Primrec (fun z => test (b z) (p z) (q z) (X z) (Y z) (B z)) := by
  have in' := inside_pr hX hY hB
  have cost' : Primrec₂ (fun z => cost (b z) (X z) (Y z) (B z)) :=
    Primrec.ite (Primrec.eq.comp in' (Primrec.const true)) (cast_pr.comp hb) (Primrec.const (-1))
  have mark' : Primrec₂ (fun (_ : α) => mark) :=
    (Primrec.eq.comp Primrec.snd (Primrec.const O)).decide
  have xs := Primrec.list_cons.comp hX (Primrec.const [])
  have ys := Primrec.list_cons.comp hY (Primrec.const [])
  have out : Primrec₂ (fun z => outside (X z) (Y z) (B z)) := Primrec.not.comp in'
  exact Primrec.not.comp (maskRequestTest_pr (Mask.basis_pr.comp xs ys) hp hq
    (Primrec.succ.comp hB) cost' (Primrec₂.const false) out mark' ys hB)

end StripEscape

theorem stripAllTest_pr (hb : Primrec₂ b) (hp : Primrec p) (hq : Primrec q)
    (hX : Primrec X) (hY : Primrec Y) (hB : Primrec B) :
    Primrec (fun z => stripAllTest (b z) (p z) (q z) (X z) (Y z) (B z)) := by
  have tab : Primrec₂ (fun z : α × Site => fun u => b z.1 (shift u z.2)) :=
    hb.comp (Primrec.fst.comp Primrec.fst)
      (shift_pr.comp Primrec.snd (Primrec.snd.comp Primrec.fst))
  exact Primrec.list_all (residuesBox_pr.comp hp hq) (StripEscape.test_pr tab
    (hp.comp Primrec.fst) (hq.comp Primrec.fst) (hX.comp Primrec.fst)
    (hY.comp Primrec.fst) (hB.comp Primrec.fst))

#print axioms stripAllTest_iff
#print axioms stripAllTest_pr

end Arena.Finite
