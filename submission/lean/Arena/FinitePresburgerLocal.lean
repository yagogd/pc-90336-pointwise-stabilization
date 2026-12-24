import Arena.FinitePresburgerCover
import Arena.PinQuota

/-! Composition at arbitrary symbolic sites, and the local predicates
used to certify the boundary of a mask. -/

namespace Arena.Presburger

open Arena.Finite Slope

variable {α : Type} [Primcodable α] {x y : α → Env → Site} {X Y : α → Site}
  {H f : α → Signed} {b : α → Field} {U : α → Site → Prop}
  {P : α → Env → Site → Prop} {ms : α → List Site}

abbrev Height (F : α → Signed) : Prop :=
  Term (fun z ρ => F z (ρ 0,ρ 1))

abbrev Zone (A : α → Site → Prop) : Prop :=
  Rel (fun z ρ => A z (ρ 0,ρ 1))

theorem Place.eval (hx : Place x) (hh : Height H) :
    Term (fun z ρ => H z (x z ρ)) := by
  have rot : Primrec (fun i : Nat => if i = 0 then 2 else i.pred) :=
    Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0)) (Primrec.const 2) Primrec.pred
  exact hx.snd.tail.bind
    (R := fun z ρ b => H z ((x z (Presburger.tail ρ)).1,b) = ρ 0)
    (hx.fst.tail.tail.bind (R := fun z ρ a => H z (a,ρ 0) = ρ 1) (hh.graph.rename rot))

theorem Place.test (hx : Place x) (hu : Zone U) :
    Rel (fun z ρ => U z (x z ρ)) :=
  hx.snd.bind (R := fun z ρ b => U z ((x z ρ).1,b))
    (hx.fst.tail.bind (R := fun z ρ a => U z (a,ρ 0)) hu)

theorem Place.mem (hx : Place x) (hm : Primrec ms) :
    Rel (fun z ρ => x z ρ ∈ ms z) := by
  have eq : Rel (fun z : α × Site => fun ρ => x z.1 ρ = z.2) :=
    (hx.comp Primrec.fst).eq (Place.param Primrec.snd)
  exact (eq.listAny hm).congr (by intros; simp)

theorem Place.adj (hx : Place x) (hy : Place y) :
    Rel (fun z ρ => Adj (x z ρ) (y z ρ)) :=
  (hy.eq hx.E).or ((hy.eq hx.W).or ((hy.eq hx.N).or (hy.eq hx.S)))

theorem Place.allAdj (_hx : Place x)
    (he : Rel (fun z ρ => P z ρ (Arena.E (x z ρ))))
    (hw : Rel (fun z ρ => P z ρ (Arena.W (x z ρ))))
    (hn : Rel (fun z ρ => P z ρ (Arena.N (x z ρ))))
    (hs : Rel (fun z ρ => P z ρ (Arena.S (x z ρ)))) :
    Rel (fun z ρ => ∀ y, Adj (x z ρ) y → P z ρ y) := by
  refine (he.and (hw.and (hn.and hs))).congr ?_
  intro z ρ
  constructor
  · rintro ⟨e,w,n,s⟩ _ (rfl|rfl|rfl|rfl)
    · exact e
    · exact w
    · exact n
    · exact s
  · exact fun h => ⟨h _ (.inl rfl),h _ (.inr (.inl rfl)),h _ (.inr (.inr (.inl rfl))),
      h _ (.inr (.inr (.inr rfl)))⟩

theorem Place.off (hx : Place x) (hu : Zone U) :
    Term (fun z ρ => (Point.off (U z) (x z ρ) : Int)) := by
  classical
  refine (Term.ite (hx.test hu) (Term.const 0) (Term.const 1)).congr ?_
  intro z ρ
  split
  next h => rw [Point.off_true h]; rfl
  next h => rw [Point.off_false h]; rfl

theorem Place.quota (hx : Place x) (hc : Height H) (hu : Zone U) :
    Rel (fun z ρ => Point.SQuota (H z) (U z) (x z ρ)) := by
  have inc := (((hx.E.off hu).add (hx.W.off hu)).add (hx.N.off hu)).add (hx.S.off hu)
  exact (((hx.eval hc).add inc).le (Term.const 3)).congr (fun _ _ => by
    simp only [Point.SQuota,incoming,Int.natCast_add])

theorem Place.res (hx : Place x) (hb : Height (fun z y => (b z y : Int))) (hh : Height H) :
    Term (fun z ρ => Slope.res (b z) (H z) (x z ρ)) :=
  ((hx.eval hb).add ((hx.eval hh).scale (Primrec.const 4))).sub
    ((((hx.E.eval hh).add (hx.W.eval hh)).add (hx.N.eval hh)).add (hx.S.eval hh))

theorem Place.goodAt (hx : Place x) (hb : Height (fun z y => (b z y : Int))) (hh : Height H) :
    Rel (fun z ρ => At (b z) (H z) (x z ρ)) :=
  ((hx.res (b:=b) hb hh).le (Term.const 3)).congr (fun _ _ => by
    unfold At Slope.res
    omega)

theorem good_pr (hb : Height (fun z y => (b z y : Int))) (hh : Height H) :
    PrimrecPred (fun z => Good (b z) (H z)) := by
  unfold Good
  apply allSites
  exact Place.current.goodAt (b:=b) hb hh

theorem patch_pr {xs : α → List (Site × Nat)} (hb : Height (fun z y => (b z y : Int)))
    (hs : Primrec xs) (hh : Height H) (hf : Height f) (hu : Zone U) :
    PrimrecPred (fun z => Pinned.Patch (b z) (xs z) (H z) (f z) (U z)) := by
  unfold Pinned.Patch
  apply allSites
  have hc : Height (fun z => Slope.res (b z) (H z)) := Place.current.res (b:=b) hb hh
  have hz : Zone (fun z y => Pinned.Hit (H z) (f z) y ∨ U z y) := (hh.lt hf).or hu
  exact hu.imp ((Place.current.mem (sources_pr.comp hs)).not.and (Place.current.quota hc hz))

end Arena.Presburger
