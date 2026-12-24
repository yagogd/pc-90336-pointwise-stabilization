import Arena.AltTraceMatch
import Arena.AltBandEffective

/-! Primitive recursion for equality on a central cylinder window. -/
namespace Arena.Alt.Face
open Arena.Slope Arena.Finite

variable {α : Type} [Primcodable α] {f : α → Face} {b : α → Field}
  {g V W : α → Signed} {D B k : α → Nat}

private theorem max_match_pr : Primrec₂ (fun x y : Int => max x y) := by
  refine (Primrec.ite (le_pr.comp Primrec.fst Primrec.snd) Primrec.snd Primrec.fst).of_eq ?_
  intro z
  change (if z.1 ≤ z.2 then z.2 else z.1) = max z.1 z.2
  split <;> omega

namespace GeometryPR

variable (a : GeometryPR f)
include a

theorem reach_full_pr (hk : Primrec k) (hB : Primrec B) :
    Primrec (fun z => (f z).reach (k z) (B z)) :=
  Primrec.nat_add.comp
    (Primrec.nat_add.comp (Primrec.nat_add.comp a.hp a.hq)
      (Primrec.nat_mul.comp hk (radius_pr.comp (a.lattice_pr a.ht))))
    (Primrec.nat_mul.comp hB (radius_pr.comp (a.lattice_pr a.hs)))

theorem windowTest_pr (hb : Primrec₂ b) (hD : Primrec D) (hB : Primrec B) (hg : Primrec₂ g) :
    Primrec (fun z => (f z).windowTest (b z) (D z) (B z) (g z)) :=
  Primrec.and.comp (a.risingTest_pr hb hD (cast_pr.comp hB) hg)
    (a.flip.risingTest_pr hb hD (cast_pr.comp hB) hg)

theorem matchCheck_pr (hB : Primrec B) (hk : Primrec k) (hV : Primrec₂ V)
    (hW : Primrec₂ W) (hg : Primrec₂ g) :
    Primrec (fun z => (f z).matchCheck (B z) (k z) (V z) (W z) (g z)) := by
  unfold matchCheck
  apply Primrec.list_all (fortSquare_pr.comp (a.reach_full_pr hk hB))
  have a' : GeometryPR (fun z : α × Site => f z.1) := a.pull Primrec.fst
  exact Primrec.or.comp (Primrec.nat_lt.comp (hB.comp Primrec.fst)
    (abs_pr.comp (a'.Y_pr Primrec.snd))).decide
    (Primrec.eq.comp hW (max_match_pr.comp hV hg)).decide

theorem cellField_pr {u : α → Field} (hu : Primrec₂ u) :
    Primrec₂ (fun z => (f z).cellField (u z)) :=
  cast_pr.comp (hu.comp Primrec.fst ((a.pull Primrec.fst).slice_pr Primrec.snd))

end GeometryPR

theorem windowMatch_pr (a : GeometryPR f) (hb : Primrec₂ b) (hD : Primrec D)
    (hB : Primrec B) (hk : Primrec k) (hV : Primrec₂ V) (hW : Primrec₂ W) :
    Primrec (fun z => (f z).windowMatch (b z) (D z) (B z) (k z) (V z) (W z)) := by
  have rad := a.reach_pr (a.collar_pr (cast_pr.comp hB))
  have size := Primrec.nat_add.comp (abs_pr.comp (hW.comp Primrec.id (Primrec.const O)))
    (Primrec.nat_mul.comp hD rad)
  unfold windowMatch
  apply anyLabel_pr size (fortSquare_pr.comp rad)
  have a' : GeometryPR (fun z : α × Table => f z.1) := a.pull Primrec.fst
  have read : Primrec₂ (fun z : α × Table => lookup z.2) := Finite.pull lookup_pr Primrec.snd
  have hg := a'.cellField_pr read
  exact Primrec.and.comp (a'.matchCheck_pr (hB.comp Primrec.fst) (hk.comp Primrec.fst)
      (weakenSigned hV) (weakenSigned hW) hg)
    (a'.windowTest_pr (weaken hb) (hD.comp Primrec.fst) (hB.comp Primrec.fst) hg)

#print axioms windowMatch_pr
end Arena.Alt.Face
