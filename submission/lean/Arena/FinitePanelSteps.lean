import Arena.FinitePanelRoute

/-! The three bounded path tests have primitive-recursive compilers
even when the two heights are unrelated Presburger functions. -/

namespace Arena.Finite

open Pinned Presburger

variable {α : Type} [Primcodable α] {H f : α → Signed} {X Y : α → Site}
  {m M i j A L : α → Int} {n : α → Nat}

theorem inside_pr (hH : Height H) (hf : Height f) (hm : Primrec m) (hX : Primrec X)
    (hY : Primrec Y) (hi : Primrec i) (hj : Primrec j) :
    PrimrecPred (fun z => Inside (H z) (f z) (m z) (X z) (Y z) (i z) (j z)) := by
  unfold Inside
  apply allSites
  have x := Place.current (α:=α)
  exact ((hH.sub hf).lt (Term.param hm)).imp
    (((Term.param hi).lt (x.projection hX)).and ((Term.param hj).lt (x.projection hY)))

theorem drainStep_pr (hH : Height H) (hf : Height f) (hm : Primrec m) (hX : Primrec X)
    (hY : Primrec Y) (hM : Primrec M) (hn : Primrec n) :
    PrimrecPred (fun z => DrainStep (H z) (f z) (m z) (X z) (Y z) (M z) (n z)) := by
  unfold DrainStep
  apply allSites
  have x := Place.current (α:=α)
  have w := Place.current (α:=α × Site)
  have y := w.shift (Place.param Primrec.snd)
  have low : Zone (fun z u => H z u < f z u + m z) := hH.lt (hf.add (Term.param hm))
  have seek := x.finds low hn (T := fun z u v => projection (Y z) v < projection (Y z) u)
    ((y.projection (hY.comp Primrec.fst)).lt (w.projection (hY.comp Primrec.fst)))
  exact low.imp (((x.projection hX).le (Term.param hM)).and
    (((x.projection hY).le (Term.param hM)).or seek))

theorem spillStep_pr (hH : Height H) (hf : Height f) (hm : Primrec m) (hX : Primrec X)
    (hY : Primrec Y) (hi : Primrec i) (hA : Primrec A) (hL : Primrec L) (hn : Primrec n) :
    PrimrecPred (fun z => SpillStep (H z) (f z) (m z) (X z) (Y z) (i z) (A z) (L z) (n z)) := by
  unfold SpillStep
  apply allSites
  have x := Place.current (α:=α)
  have w := Place.current (α:=α × Site)
  have y := w.shift (Place.param Primrec.snd)
  have high := (hf.add (Term.param hm)).lt hH
  have zone : Zone (fun z u => f z u + m z < H z u ∧ A z ≤ projection (Y z) u) :=
    high.and ((Term.param hA).le (x.projection hY))
  apply high.imp
  apply ((Term.param hL).le (x.projection hY)).imp
  apply x.finds zone hn
  exact ((y.projection (hX.comp Primrec.fst)).le (Term.param (hi.comp Primrec.fst))).or
    ((w.projection (hY.comp Primrec.fst)).lt (y.projection (hY.comp Primrec.fst)))

theorem crossStep_pr (hH : Height H) (hf : Height f) (hm : Primrec m) (hX : Primrec X)
    (hY : Primrec Y) (hi : Primrec i) (hA : Primrec A) (hL : Primrec L) (hn : Primrec n) :
    PrimrecPred (fun z => CrossStep (H z) (f z) (m z) (X z) (Y z) (i z) (A z) (L z) (n z)) := by
  unfold CrossStep
  apply allSites
  have x := Place.current (α:=α)
  have y := (Place.current (α:=α × Site)).shift (Place.param Primrec.snd)
  have high := (hf.add (Term.param hm)).lt hH
  have zone : Zone (fun z u => f z u + m z < H z u ∧ A z ≤ projection (Y z) u) :=
    high.and ((Term.param hA).le (x.projection hY))
  apply high.imp
  apply ((Term.param hL).le (x.projection hY)).imp
  apply x.finds zone hn
  exact (y.projection (hX.comp Primrec.fst)).le (Term.param (hi.comp Primrec.fst))

#print axioms crossStep_pr
#print axioms spillStep_pr
#print axioms drainStep_pr

end Arena.Finite
