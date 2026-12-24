import Arena.FiniteAtlas
import Arena.FinitePinsEffective

/-! Primitive recursion for clipped projection tables and the finite
universal quantifier on signatures. -/

namespace Arena.Finite

open Alt

variable {α : Type} [Primcodable α] {ns : α → List Site} {P Q D : α → Nat}
  {x y : α → Site} {t : α → Table}

theorem atlasClip_pr : Primrec₂ clip := by
  let low := fun H y : Int => min H y
  have hl : Primrec₂ low := by
    refine (Primrec.ite (le_pr.comp Primrec.fst Primrec.snd) Primrec.fst Primrec.snd).of_eq ?_
    intro z; change (if z.1 ≤ z.2 then z.1 else z.2) = min z.1 z.2
    split <;> omega
  have hu : Primrec₂ (fun H y : Int => max H y) := by
    refine (Primrec.ite (le_pr.comp Primrec.fst Primrec.snd) Primrec.snd Primrec.fst).of_eq ?_
    intro z; change (if z.1 ≤ z.2 then z.2 else z.1) = max z.1 z.2
    split <;> omega
  exact hu.comp (neg_pr.comp Primrec.fst) hl

theorem sameTest_pr (hn : Primrec ns) (hp : Primrec P) (hq : Primrec Q)
    (hd : Primrec D) (hx : Primrec x) (hy : Primrec y) :
    Primrec (fun z => sameTest (ns z) (P z) (Q z) (D z) (x z) (y z)) := by
  have cut {w : α → Site} (hw : Primrec w) :
      Primrec₂ (fun z n => clip (D z) (projection n (w z))) :=
    atlasClip_pr.comp (cast_pr.comp (hd.comp Primrec.fst))
      (projection_pr.comp Primrec.snd (hw.comp Primrec.fst))
  exact Primrec.and.comp (Primrec.and.comp
    (Primrec.eq.comp (residue_pr.comp (Primrec.fst.comp hx) hp)
      (residue_pr.comp (Primrec.fst.comp hy) hp)).decide
    (Primrec.eq.comp (residue_pr.comp (Primrec.snd.comp hx) hq)
      (residue_pr.comp (Primrec.snd.comp hy) hq)).decide)
    (Primrec.list_all hn (Primrec.eq.comp₂ (cut hx) (cut hy)).decide)

theorem atlasRead_pr (hn : Primrec ns) (hp : Primrec P) (hq : Primrec Q)
    (hd : Primrec D) (ht : Primrec t) :
    Primrec₂ (fun z => atlasRead (ns z) (P z) (Q z) (D z) (t z)) := by
  let step := fun (z : α × Site) (r : (Site × Nat) × Nat) =>
    bif sameTest (ns z.1) (P z.1) (Q z.1) (D z.1) z.2 r.1.1 then r.1.2 else r.2
  have root : Primrec (fun z : (α × Site) × (Site × Nat) × Nat => z.1.1) :=
    Primrec.fst.comp Primrec.fst
  have hs : Primrec₂ step := Primrec.cond
    (sameTest_pr (hn.comp root) (hp.comp root) (hq.comp root) (hd.comp root)
      (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))
    (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr (ht.comp Primrec.fst) (Primrec.const 0) hs

theorem atlasSize_pr : Primrec atlasSize :=
  Primrec.succ.comp (sumNat_pr.comp (Primrec.list_map Primrec.id (radius_pr.comp₂ Primrec₂.right)))

theorem atlasSpan_pr (hn : Primrec ns) (hp : Primrec P) (hq : Primrec Q) (hd : Primrec D) :
    Primrec (fun z => atlasSpan (ns z) (P z) (Q z) (D z)) :=
  Primrec.nat_add.comp hd (Primrec.nat_mul.comp (atlasSize_pr.comp hn)
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp hp hq) (atlasSize_pr.comp hn)))

theorem atlasBound_pr (hn : Primrec ns) (hp : Primrec P) (hq : Primrec Q) (hd : Primrec D) :
    Primrec (fun z => atlasBound (ns z) (P z) (Q z) (D z)) :=
  Primrec.nat_mul.comp (Primrec.nat_add.comp (atlasSize_pr.comp hn) (atlasSize_pr.comp hn))
    (atlasSpan_pr hn hp hq hd)

theorem atlasAll_pr {test : α → Site → Bool} (hn : Primrec ns) (hp : Primrec P)
    (hq : Primrec Q) (hd : Primrec D) (ht : Primrec₂ test) :
    Primrec (fun z => atlasAll (ns z) (P z) (Q z) (D z) (test z)) :=
  Primrec.list_all (fortSquare_pr.comp (atlasBound_pr hn hp hq hd)) ht

end Arena.Finite
