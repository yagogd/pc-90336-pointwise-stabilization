import Arena.AltTraceSample
import Arena.AltTraceEffective
import Arena.FiniteAtlasEffective

/-! Primitive recursion for exhaustive tail masks and sampled traces.
The shape and the ray list are parameters, not fixed advice. -/
namespace Arena.Alt.Trace
open Arena.Point Arena.Slope Arena.Finite

variable {α : Type} [Primcodable α] {ns V : α → List Site} {rs : α → Rays}
  {P Q D A k : α → Nat} {X : α → Site} {base B : α → Region} {H : α → Signed}
  {t : α → Table}

theorem names_pr (hn : Primrec ns) (hr : Primrec rs) :
    Primrec (fun z => names (ns z) (rs z)) :=
  Primrec.list_append.comp hn (Primrec.list_append.comp
    (Primrec.list_map hr (Primrec.fst.comp Primrec.snd))
    (Primrec.list_map hr (Primrec.snd.comp Primrec.snd)))

theorem factors_pr : Primrec factors := by
  have one : Primrec (fun n : Nat => max 1 n) := by
    refine (Primrec.ite (Primrec.nat_lt.comp Primrec.id (Primrec.const 1))
      (Primrec.const 1) Primrec.id).of_eq ?_
    intro z; change (if z < 1 then 1 else z) = max 1 z; split <;> omega
  let step := fun (_ : Rays) (r : (Site × Site) × Nat) =>
    max 1 (projection r.1.1 r.1.1).natAbs * r.2
  have x : Primrec (fun z : Rays × (Site × Site) × Nat => z.2.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have hs : Primrec₂ step := Primrec.nat_mul.comp (one.comp (abs_pr.comp (projection_pr.comp x x)))
    (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr Primrec.id (Primrec.const 1) hs

theorem period_pr (hp : Primrec P) (hq : Primrec Q) (hr : Primrec rs) :
    Primrec (fun z => period (P z) (Q z) (rs z)) :=
  Primrec.nat_mul.comp (Primrec.nat_mul.comp hp hq) (factors_pr.comp hr)

theorem depth_pr : Primrec₂ depth :=
  Primrec.succ.comp Primrec.nat_add

theorem lanes_pr (ha : Primrec A) (hr : Primrec rs) :
    Primrec₂ (fun z => lanes (A z) (rs z)) := by
  unfold Primrec₂ lanes
  apply Primrec.list_any (hr.comp Primrec.fst)
  have x : Primrec (fun z : (α × Site) × Site × Site => z.1.2) :=
    Primrec.snd.comp Primrec.fst
  exact Primrec.and.comp
    (Primrec.nat_le.comp (abs_pr.comp (projection_pr.comp (Primrec.snd.comp Primrec.snd) x))
      (ha.comp (Primrec.fst.comp Primrec.fst))).decide
    (le_pr.comp (Primrec.const 0) (projection_pr.comp (Primrec.fst.comp Primrec.snd) x)).decide

theorem maskTables_pr (hn : Primrec ns) (hp : Primrec P) (hq : Primrec Q)
    (hd : Primrec D) (ha : Primrec A) (hr : Primrec rs) :
    Primrec (fun z => maskTables (ns z) (P z) (Q z) (D z) (A z) (rs z)) := by
  have h := period_pr hp hq hr
  exact tables_pr.comp (Primrec.const 1) (fortSquare_pr.comp
    (atlasBound_pr (names_pr hn hr) h h (depth_pr.comp hd ha)))

theorem mask_pr (hn : Primrec ns) (hp : Primrec P) (hq : Primrec Q)
    (hd : Primrec D) (ha : Primrec A) (hr : Primrec rs)
    (hb : Primrec₂ base) (ht : Primrec t) :
    Primrec₂ (fun z => mask (ns z) (P z) (Q z) (D z) (A z) (rs z) (base z) (t z)) := by
  have h := period_pr hp hq hr
  have read := atlasRead_pr (names_pr hn hr) h h (depth_pr.comp hd ha) ht
  exact Primrec.or.comp hb (Primrec.and.comp (lanes_pr ha hr)
    (Primrec.nat_lt.comp (Primrec.const 0) read).decide)

theorem marked_pr (hH : Primrec₂ H) (hB : Primrec₂ B) :
    Primrec₂ (fun z => marked (H z) (B z)) := by
  have bt : Primrec Bool.toNat := by
    refine (Primrec.cond Primrec.id (Primrec.const 1) (Primrec.const 0)).of_eq ?_
    intro z; cases z <;> rfl
  exact add_pr.comp hH (cast_pr.comp (bt.comp hB))

theorem sample_pr (hn : Primrec ns) (hv : Primrec V) (hk : Primrec k)
    (hd : Primrec D) (hH : Primrec₂ H) (hx : Primrec X) :
    Primrec₂ (fun z => sample (ns z) (V z) (k z) (D z) (H z) (X z)) := by
  have size := Primrec.nat_add.comp (atlasSize_pr.comp hn) (atlasSize_pr.comp hv)
  have index : Primrec₂ (fun z => sampleIndex (ns z) (V z) (D z)) :=
    Primrec.succ.comp (Primrec.nat_add.comp (hd.comp Primrec.fst)
      (Primrec.nat_mul.comp (size.comp Primrec.fst) (radius_pr.comp Primrec.snd)))
  have step := Face.GeometryPR.times_pr.comp (cast_pr.comp hk) hx
  exact hH.comp Primrec.fst (Face.GeometryPR.shift_pr.comp Primrec.snd
    (Face.GeometryPR.times_pr.comp (cast_pr.comp index) (step.comp Primrec.fst)))

theorem maskTrace_pr (hn : Primrec ns) (hv : Primrec V) (hp : Primrec P)
    (hq : Primrec Q) (hd : Primrec D) (ha : Primrec A) (hr : Primrec rs)
    (hH : Primrec₂ H) (hB : Primrec₂ B) (hx : Primrec X) :
    Primrec₂ (fun z => maskTrace (ns z) (V z) (P z) (Q z) (D z) (A z) (rs z)
      (H z) (B z) (X z)) :=
  sample_pr (names_pr hn hr) hv (period_pr hp hq hr) (depth_pr.comp hd ha)
    (marked_pr hH hB) hx

#print axioms mask_pr
#print axioms maskTables_pr
#print axioms maskTrace_pr
end Arena.Alt.Trace
