import Arena.FinitePresburgerTerm
import Arena.FiniteShapeEffective
import Arena.PointDecline

/-! Symbolic sites, including input-dependent displacements, and
two-dimensional quantifiers reduced to integer quantifiers. -/

namespace Arena.Presburger

open Arena.Finite Slope

variable {α β : Type} [Primcodable α] [Primcodable β]

structure Place (x : α → Env → Site) : Prop where
  fst : Term (fun z ρ => (x z ρ).1)
  snd : Term (fun z ρ => (x z ρ).2)

variable {x y : α → Env → Site} {v u : α → Site} {p q r : α → Nat} {P : α → Site → Prop}

theorem Place.comp (hx : Place x) {g : β → α} (hg : Primrec g) :
    Place (fun z ρ => x (g z) ρ) := ⟨hx.fst.comp hg,hx.snd.comp hg⟩

theorem Place.tail (hx : Place x) : Place (fun z ρ => x z (tail ρ)) :=
  ⟨hx.fst.tail,hx.snd.tail⟩

theorem Place.param (hv : Primrec v) : Place (fun z _ => v z) :=
  ⟨Term.param (Primrec.fst.comp hv),Term.param (Primrec.snd.comp hv)⟩

theorem Place.const (v : Site) : Place (fun (_ : α) _ => v) := Place.param (Primrec.const v)

theorem Place.current : Place (fun (_ : α) ρ => (ρ 0,ρ 1)) :=
  ⟨Term.atIndex 0,Term.atIndex 1⟩

theorem Place.eq (hx : Place x) (hy : Place y) :
    Rel (fun z ρ => x z ρ = y z ρ) :=
  ((hx.fst.eq hy.fst).and (hx.snd.eq hy.snd)).congr (fun _ _ => Prod.ext_iff.symm)

theorem Place.shift (hx : Place x) (hy : Place y) :
    Place (fun z ρ => shift (x z ρ) (y z ρ)) :=
  ⟨hx.fst.add hy.fst,hx.snd.add hy.snd⟩

theorem Place.vec (hx : Place x) (hy : Place y) :
    Place (fun z ρ => vec (x z ρ) (y z ρ)) :=
  ⟨hy.fst.sub hx.fst,hy.snd.sub hx.snd⟩

theorem Place.E (hx : Place x) : Place (fun z ρ => E (x z ρ)) :=
  ⟨hx.fst.add (Term.const 1),hx.snd⟩

theorem Place.W (hx : Place x) : Place (fun z ρ => W (x z ρ)) :=
  ⟨hx.fst.sub (Term.const 1),hx.snd⟩

theorem Place.N (hx : Place x) : Place (fun z ρ => N (x z ρ)) :=
  ⟨hx.fst,hx.snd.add (Term.const 1)⟩

theorem Place.S (hx : Place x) : Place (fun z ρ => S (x z ρ)) :=
  ⟨hx.fst,hx.snd.sub (Term.const 1)⟩

theorem Place.projection (hx : Place x) (hv : Primrec v) :
    Term (fun z ρ => projection (v z) (x z ρ)) :=
  (hx.fst.scale (Primrec.fst.comp hv)).add (hx.snd.scale (Primrec.snd.comp hv))

theorem Place.dot (hx : Place x) (hv : Primrec v) :
    Term (fun z ρ => dot (v z) (x z ρ)) := hx.projection hv

theorem Place.radius (hx : Place x) : Term (fun z ρ => (radius (x z ρ) : Int)) :=
  (hx.fst.abs.add hx.snd.abs).congr (by intros; rw [Arena.radius,Int.natCast_add])

theorem Place.cell (hx : Place x) (hp : Primrec p) (hq : Primrec q) :
    Place (fun z ρ => cell (p z) (q z) (x z ρ)) :=
  ⟨hx.fst.divNat hp,hx.snd.divNat hq⟩

theorem Place.repOf (hx : Place x) (hp : Primrec p) (hq : Primrec q) :
    Place (fun z ρ => repOf (p z) (q z) (x z ρ)) :=
  ⟨(hx.fst.modNat hp).toNat,(hx.snd.modNat hq).toNat⟩

theorem Place.cone (hx : Place x) (hu : Primrec u) (hv : Primrec v) (hr : Primrec r) :
    Rel (fun z ρ => Point.Cone (u z) (v z) (r z) (x z ρ)) :=
  ((Term.nat hr).le (hx.projection hu)).and ((Term.nat hr).le (hx.projection hv))

theorem Place.side (hx : Place x) (hv : Primrec v) (hr : Primrec r) :
    Rel (fun z ρ => Point.Side (v z) (r z) (x z ρ)) :=
  (Term.nat hr).le (hx.projection hv)

theorem allSites (h : Rel (fun z ρ => P z (ρ 0,ρ 1))) :
    PrimrecPred (fun z => ∀ x, P z x) := by
  refine h.forallEnv.of_eq ?_
  intro z
  exact ⟨fun t x => t (push (push (fun _ => 0) x.2) x.1),fun t _ => t _⟩

theorem someSite (h : Rel (fun z ρ => P z (ρ 0,ρ 1))) :
    PrimrecPred (fun z => ∃ x, P z x) := by
  refine h.existsEnv.of_eq ?_
  intro z
  exact ⟨fun ⟨_,t⟩ => ⟨_,t⟩,fun ⟨x,t⟩ => ⟨push (push (fun _ => 0) x.2) x.1,t⟩⟩

theorem exteriorSites (h : Rel (fun z ρ => P z (ρ 0,ρ 1))) :
    PrimrecPred (fun z => ∃ R : Nat, ∀ x, R < radius x → P z x) := by
  have t := ((Term.atIndex 2).lt Place.current.radius).imp h
  refine ((t.forallAt 1).forallAt 0).existsEnv.of_eq ?_
  intro z
  change (∃ ρ : Env, ∀ a b, ρ 2 < (radius (a,b) : Int) → P z (a,b)) ↔ _
  constructor
  · rintro ⟨ρ,all⟩
    exact ⟨(ρ 2).toNat,fun x hx => all x.1 x.2 (by change ρ 2 < (radius x : Int); omega)⟩
  · rintro ⟨R,all⟩
    exact ⟨fun _ => R,fun a b h => all (a,b) (Int.ofNat_lt.mp h)⟩

end Arena.Presburger
