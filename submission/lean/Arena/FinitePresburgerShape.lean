import Arena.FinitePresburgerAtlas
import Arena.PinRoof
import Arena.PointCodesEffective

/-! The maximum over an input-dependent finite set of directions is
recognized by a maximizing direction and the inequalities against all
directions. In particular no symbolic multiplication is required. -/

namespace Arena.Presburger

open Arena.Finite Slope

variable {α : Type} [Primcodable α] {x : α → Env → Site} {X Y n : α → Site}
  {p q k d : α → Nat} {V : α → List Site} {t : α → ShapeCode} {H : α → Signed}

theorem Place.support (hx : Place x) (hV : Primrec V) :
    Term (fun z ρ => support (V z) (x z ρ)) := by
  have hs : Term (fun z : α × Site => fun ρ => Arena.projection z.2 (x z.1 (Presburger.tail ρ))) :=
    (hx.tail.comp Primrec.fst).projection Primrec.snd
  have hw := Primrec.list_cons.comp (Primrec.const O) hV
  refine ((((Term.atIndex 0).eq hs).listAny hw).and
    ((hs.le (Term.atIndex 0)).listAll hw)).congr ?_
  intro z ρ
  constructor
  · rintro ⟨⟨n,hn,eq⟩,le⟩
    obtain ⟨m,hm,hit⟩ := support_hit (V z) (x z (Presburger.tail ρ))
    exact Int.le_antisymm (Int.le_trans (Int.le_of_eq hit) (le m hm))
      (Int.le_trans (Int.le_of_eq eq) (support_ge hn _))
  · intro eq
    rw [← eq]
    exact ⟨support_hit ..,fun _ hn => support_ge hn _⟩

theorem Place.plane (hx : Place x) (hV : Primrec V) (hk : Primrec k) :
    Term (fun z ρ => plane (V z) (k z) (x z ρ)) :=
  (hx.support hV).divNat hk

theorem Place.shapeOffset (hx : Place x) (ht : Primrec t) :
    Term (fun z ρ => shapeOffset (t z) (x z ρ)) :=
  hx.read (Primrec.fst.comp ht)
    (Primrec.succ.comp (Primrec.fst.comp (Primrec.snd.comp ht)))
    (Primrec.succ.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp ht))))
    (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp ht))))
    (fun _ => Nat.succ_pos _) (fun _ => Nat.succ_pos _) (pullSigned shapeOffset_pr ht)
    (fun z => shapeOffset_uniform (t z))

theorem Place.shapeRead (hx : Place x) (hV : Primrec V) (hk : Primrec k) (ht : Primrec t) :
    Term (fun z ρ => shapeRead (V z) (k z) (t z) (x z ρ)) :=
  (hx.plane hV hk).add (hx.shapeOffset ht)

theorem lifted_pr (hp : Primrec p) (hq : Primrec q) (hV : Primrec V) :
    Primrec (fun z => Pinned.lifted (p z) (q z) (V z)) :=
  Primrec.list_map hV (Point.liftSlope_pr (hp.comp Primrec.fst) (hq.comp Primrec.fst) Primrec.snd)

theorem nearHull_pr (hp : Primrec p) (hq : Primrec q) (hV : Primrec V)
    (hh : Term (fun z ρ => H z (ρ 0,ρ 1))) (hd : Primrec d) :
    PrimrecPred (fun z => Pinned.NearHull (p z) (q z) (V z) (H z) (d z)) := by
  unfold Pinned.NearHull
  apply allSites
  have scaled := hh.scale (mul_pr.comp (cast_pr.comp hp) (cast_pr.comp hq))
  have roof := Place.current.support (lifted_pr hp hq hV)
  exact (((scaled.sub roof).abs.le (Term.nat hd))).congr (fun _ _ => Int.ofNat_le)

theorem coercive_pr (hX : Primrec X) (hY : Primrec Y)
    (hh : Term (fun z ρ => H z (ρ 0,ρ 1))) (hn : Primrec n) :
    PrimrecPred (fun z => Point.Coercive (Point.Cone (X z) (Y z)) (H z) (n z)) := by
  have cone := Place.current.cone hX hY (Primrec.const 0)
  have cond := (cone.and (hh.le (Term.atIndex 2))).imp
    ((Place.current.projection hn).le (Term.atIndex 3))
  refine (((cond.forallAt 1).forallAt 0).existsAt 3).forallEnv.of_eq ?_
  intro z
  change (∀ ρ : Env, ∃ B : Int, ∀ a b, Point.Cone (X z) (Y z) 0 (a,b) ∧ H z (a,b) ≤ ρ 2 →
    projection (n z) (a,b) ≤ B) ↔ _
  constructor
  · intro all m
    obtain ⟨B,hB⟩ := all (fun _ => m)
    exact ⟨B,fun x => hB x.1 x.2⟩
  · intro all ρ
    obtain ⟨B,hB⟩ := all (ρ 2)
    exact ⟨B,fun a b => hB (a,b)⟩

end Arena.Presburger
