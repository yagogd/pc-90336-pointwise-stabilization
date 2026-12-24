import Arena.FiniteShapeCode
import Arena.FiniteAtlasEffective
import Arena.FinitePassEffective

/-! Primitive recursion for heights and sizes of sectorial certificates. -/

namespace Arena.Finite

open Slope Alt

variable {α : Type} [Primcodable α] {V : α → List Site} {p q k : α → Nat} {t : α → ShapeCode}

theorem vec_pr : Primrec₂ vec :=
  (sub_pr.comp (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp Primrec.fst)).pair
    (sub_pr.comp (Primrec.snd.comp Primrec.snd) (Primrec.snd.comp Primrec.fst))

theorem support_pr : Primrec₂ support := by
  let step := fun (z : List Site × Site) (r : Site × Int) => max (projection r.1 z.2) r.2
  have hs : Primrec₂ step := intMax_pr.comp
    (projection_pr.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.fst))
    (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr Primrec.fst (Primrec.const 0) hs

theorem plane_pr (hv : Primrec V) (hk : Primrec k) :
    Primrec₂ (fun a => plane (V a) (k a)) :=
  quotient_pr.comp (support_pr.comp (hv.comp Primrec.fst) Primrec.snd) (hk.comp Primrec.fst)

theorem planeNormals_pr : Primrec planeNormals := by
  have list : Primrec (fun V : List Site => O :: V) := Primrec.list_cons.comp (Primrec.const O) Primrec.id
  unfold planeNormals
  apply Primrec.list_flatMap list
  unfold Primrec₂
  apply Primrec.list_map (list.comp Primrec.fst)
  exact vec_pr.comp (Primrec.snd.comp Primrec.fst) Primrec.snd

theorem planeDepth_pr : Primrec planeDepth :=
  Primrec.succ.comp (Primrec.nat_double.comp (atlasSize_pr.comp planeNormals_pr))

theorem shapeOffset_pr : Primrec₂ shapeOffset := by
  have hs : Primrec (@Prod.snd (List Site) (Nat × Nat × Nat × Nat × Table)) := Primrec.snd
  have h₁ := Primrec.snd.comp hs
  have h₂ := Primrec.snd.comp h₁
  have h₃ := Primrec.snd.comp h₂
  exact unbias_pr (Primrec.fst.comp h₃) (atlasRead_pr Primrec.fst
    (Primrec.succ.comp (Primrec.fst.comp hs)) (Primrec.succ.comp (Primrec.fst.comp h₁))
    (Primrec.fst.comp h₂) (Primrec.snd.comp h₃))

theorem shapeRead_pr (hv : Primrec V) (hk : Primrec k) (ht : Primrec t) :
    Primrec₂ (fun a => shapeRead (V a) (k a) (t a)) :=
  add_pr.comp₂ (plane_pr hv hk) (pullSigned shapeOffset_pr ht)

theorem shapeN_pr : Primrec₂ shapeN :=
  Primrec.list_append.comp (planeNormals_pr.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)

theorem shapeP_pr (hp : Primrec p) (hk : Primrec k) (ht : Primrec t) :
    Primrec (fun a => shapeP (p a) (k a) (t a)) :=
  Primrec.nat_mul.comp (Primrec.nat_mul.comp hp hk)
    (Primrec.succ.comp (Primrec.fst.comp (Primrec.snd.comp ht)))

theorem shapeQ_pr (hq : Primrec q) (hk : Primrec k) (ht : Primrec t) :
    Primrec (fun a => shapeQ (q a) (k a) (t a)) :=
  Primrec.nat_mul.comp (Primrec.nat_mul.comp hq hk)
    (Primrec.succ.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp ht))))

theorem shapeD_pr : Primrec₂ shapeD :=
  Primrec.nat_add.comp (Primrec.nat_add.comp (planeDepth_pr.comp Primrec.fst)
    (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))
    (atlasSize_pr.comp (Primrec.fst.comp Primrec.snd))

end Arena.Finite
