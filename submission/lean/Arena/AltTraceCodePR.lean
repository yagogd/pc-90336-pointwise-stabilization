import Arena.AltTraceCode
import Arena.AltTraceTestPR
import Arena.PointCodesEffective
import Arena.FiniteJumpEffective

/-! Primitive recursion for arbitrary ray lists, without a bound on
their length or an oracle for choosing the correct directions. -/
namespace Arena.Alt.Trace
open Arena.Point Arena.Slope Arena.Finite

variable {α : Type} [Primcodable α] {p q P Q D A B : α → Nat} {b : α → Field}
    {ns V : α → List Site} {c : α → RayCode} {cs : α → List RayCode}
    {base bits : α → Region} {H : α → Signed}

theorem readGeo_pr (hp : Primrec p) (hq : Primrec q) (hc : Primrec c) :
    Face.GeometryPR (fun z => readQuad (p z) (q z) (c z).1) := by
  have f := readQuad_pr hp hq (Primrec.fst.comp hc)
  exact ⟨f.p,f.q,f.t,f.s⟩

theorem ray_pr (hp : Primrec p) (hq : Primrec q) (hc : Primrec c) :
    Primrec (fun z => ray (p z) (q z) (c z)) := by
  have f := readQuad_pr hp hq (Primrec.fst.comp hc)
  exact ((readGeo_pr hp hq hc).lattice_pr f.t).pair
    (faceAxis_pr f (Primrec.fst.comp (Primrec.snd.comp hc)))

theorem rays_pr (hp : Primrec p) (hq : Primrec q) (hc : Primrec cs) :
    Primrec (fun z => rays (p z) (q z) (cs z)) :=
  Primrec.list_map hc (ray_pr (hp.comp Primrec.fst) (hq.comp Primrec.fst) Primrec.snd)

theorem rayCheck_pr (hb : Primrec₂ b) (hp : Primrec p) (hq : Primrec q)
    (hv : Primrec V) (hc : Primrec c) :
    Primrec (fun z => rayCheck (b z) (p z) (q z) (V z) (c z)) := by
  have f := readQuad_pr hp hq (Primrec.fst.comp hc)
  have g := readGeo_pr hp hq hc
  have t := g.lattice_pr f.t
  exact Primrec.and.comp (Primrec.and.comp (frame_pr hp hq f)
    (Primrec.list_all hv (le_pr.comp (projection_pr.comp Primrec.snd (t.comp Primrec.fst))
      (Primrec.const 0)).decide)) (Face.cylTest_pr g hb (Primrec.snd.comp (Primrec.snd.comp hc)))

theorem checkRays_pr (hb : Primrec₂ b) (hp : Primrec p) (hq : Primrec q)
    (hv : Primrec V) (hc : Primrec cs) :
    Primrec (fun z => checkRays (b z) (p z) (q z) (V z) (cs z)) :=
  Primrec.list_all hc (rayCheck_pr (Finite.pull hb Primrec.fst) (hp.comp Primrec.fst)
    (hq.comp Primrec.fst) (hv.comp Primrec.fst) Primrec.snd)

theorem tryMatch_pr (hb : Primrec₂ b) (hp : Primrec p) (hq : Primrec q)
    (hc : Primrec cs) (hB : Primrec B) (hn : Primrec ns) (hv : Primrec V)
    (hP : Primrec P) (hQ : Primrec Q) (hD : Primrec D) (hA : Primrec A)
    (hH : Primrec₂ H) (hbase : Primrec₂ base) (hbits : Primrec₂ bits) :
    Primrec (fun z => tryMatch (b z) (p z) (q z) (cs z) (B z) (ns z) (V z)
      (P z) (Q z) (D z) (A z) (H z) (base z) (bits z)) := by
  unfold tryMatch
  apply Primrec.list_all hc
  have g := readGeo_pr (hp.comp (Primrec.fst (β:=RayCode))) (hq.comp Primrec.fst) Primrec.snd
  exact matchTest_pr g (Finite.pull hb Primrec.fst)
    (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)) (hB.comp Primrec.fst)
    (hn.comp Primrec.fst) (hv.comp Primrec.fst) (hP.comp Primrec.fst) (hQ.comp Primrec.fst)
    (hD.comp Primrec.fst) (hA.comp Primrec.fst) ((rays_pr hp hq hc).comp Primrec.fst)
    (weakenSigned hH) (hbase.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
    (hbits.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)

#print axioms checkRays_pr
#print axioms tryMatch_pr
end Arena.Alt.Trace
