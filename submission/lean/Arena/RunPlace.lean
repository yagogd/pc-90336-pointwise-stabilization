import Arena.RunTerm
import Arena.FiniteShapeCode
import Arena.PointDecline

/-! Composition and quantification on symbolic sites. All procedures
return executable decisions even though the quantifiers range over
the full physical plane. -/

namespace Arena.Runtime

open Arena.Presburger (Env push)
open Arena.Finite Slope

structure Place (x : Env → Site) where
  fst : Term (fun ρ => (x ρ).1)
  snd : Term (fun ρ => (x ρ).2)

abbrev Height (F : Signed) := Term (fun ρ => F (ρ 0,ρ 1))
abbrev Zone (P : Site → Prop) := Rel (fun ρ => P (ρ 0,ρ 1))

variable {x y : Env → Site} {F : Signed} {U : Site → Prop}

def Place.tail (hx : Place x) : Place (fun ρ => x (Presburger.tail ρ)) :=
  ⟨hx.fst.tail,hx.snd.tail⟩

def Place.const (v : Site) : Place (fun _ => v) := ⟨Term.const v.1,Term.const v.2⟩

def Place.current : Place (fun ρ => (ρ 0,ρ 1)) := ⟨Term.atIndex 0,Term.atIndex 1⟩

def Place.eq (hx : Place x) (hy : Place y) : Rel (fun ρ => x ρ = y ρ) :=
  ((hx.fst.eq hy.fst).and (hx.snd.eq hy.snd)).congr (fun _ => Prod.ext_iff.symm)

def Place.ne (hx : Place x) (hy : Place y) : Rel (fun ρ => x ρ ≠ y ρ) := (hx.eq hy).not

def Place.shift (hx : Place x) (hy : Place y) : Place (fun ρ => shift (x ρ) (y ρ)) :=
  ⟨hx.fst.add hy.fst,hx.snd.add hy.snd⟩

def Place.vec (hx : Place x) (hy : Place y) : Place (fun ρ => vec (x ρ) (y ρ)) :=
  ⟨hy.fst.sub hx.fst,hy.snd.sub hx.snd⟩

def Place.E (hx : Place x) : Place (fun ρ => E (x ρ)) := ⟨hx.fst.add (Term.const 1),hx.snd⟩
def Place.W (hx : Place x) : Place (fun ρ => W (x ρ)) := ⟨hx.fst.sub (Term.const 1),hx.snd⟩
def Place.N (hx : Place x) : Place (fun ρ => N (x ρ)) := ⟨hx.fst,hx.snd.add (Term.const 1)⟩
def Place.S (hx : Place x) : Place (fun ρ => S (x ρ)) := ⟨hx.fst,hx.snd.sub (Term.const 1)⟩

def Place.projection (hx : Place x) (v : Site) : Term (fun ρ => projection v (x ρ)) :=
  (hx.fst.scale v.1).add (hx.snd.scale v.2)

def Place.dot (hx : Place x) (v : Site) : Term (fun ρ => dot v (x ρ)) := hx.projection v

def Place.radius (hx : Place x) : Term (fun ρ => (radius (x ρ) : Int)) :=
  (hx.fst.abs.add hx.snd.abs).congr (by intros; rw [Arena.radius,Int.natCast_add])

def Place.cell (hx : Place x) (p q : Nat) : Place (fun ρ => cell p q (x ρ)) :=
  ⟨hx.fst.divNat p,hx.snd.divNat q⟩

def Place.repOf (hx : Place x) (p q : Nat) : Place (fun ρ => repOf p q (x ρ)) :=
  ⟨(hx.fst.modNat p).toNat,(hx.snd.modNat q).toNat⟩

def Place.cone (hx : Place x) (X Y : Site) (r : Nat) :
    Rel (fun ρ => Point.Cone X Y r (x ρ)) :=
  ((Term.nat r).le (hx.projection X)).and ((Term.nat r).le (hx.projection Y))

def Place.side (hx : Place x) (v : Site) (r : Nat) : Rel (fun ρ => Point.Side v r (x ρ)) :=
  (Term.nat r).le (hx.projection v)

def Place.height (hx : Place x) (hh : Height F) : Term (fun ρ => F (x ρ)) :=
  .ofGraph (hx.snd.tail.bind (R := fun ρ b => F ((x (Presburger.tail ρ)).1,b) = ρ 0)
    (hx.fst.tail.tail.bind (R := fun ρ a => F (a,ρ 0) = ρ 1)
      (hh.graph.rename (fun i => if i = 0 then 2 else i.pred))))

def Place.eval (hx : Place x) (hh : Height F) : Term (fun ρ => F (x ρ)) := hx.height hh

def Place.zone (hx : Place x) (hu : Zone U) : Rel (fun ρ => U (x ρ)) :=
  hx.snd.bind (R := fun ρ b => U ((x ρ).1,b))
    (hx.fst.tail.bind (R := fun ρ a => U (a,ρ 0)) hu)

def Place.test (hx : Place x) (hu : Zone U) : Rel (fun ρ => U (x ρ)) := hx.zone hu

def Place.mem (hx : Place x) (ms : List Site) : Rel (fun ρ => x ρ ∈ ms) :=
  (Rel.listAny ms (R:=fun y ρ => x ρ = y) (fun y => hx.eq (Place.const y))).congr
    (by intros; simp)

def Place.adj (hx : Place x) (hy : Place y) : Rel (fun ρ => Adj (x ρ) (y ρ)) :=
  (hy.eq hx.E).or ((hy.eq hx.W).or ((hy.eq hx.N).or (hy.eq hx.S)))

def Place.allAdj (_hx : Place x) {P : Env → Site → Prop}
    (he : Rel (fun ρ => P ρ (Arena.E (x ρ))))
    (hw : Rel (fun ρ => P ρ (Arena.W (x ρ))))
    (hn : Rel (fun ρ => P ρ (Arena.N (x ρ))))
    (hs : Rel (fun ρ => P ρ (Arena.S (x ρ)))) :
    Rel (fun ρ => ∀ y, Adj (x ρ) y → P ρ y) := by
  refine (he.and (hw.and (hn.and hs))).congr ?_
  intro ρ
  constructor
  · rintro ⟨e,w,n,s⟩ _ (rfl|rfl|rfl|rfl)
    · exact e
    · exact w
    · exact n
    · exact s
  · exact fun h => ⟨h _ (.inl rfl),h _ (.inr (.inl rfl)),h _ (.inr (.inr (.inl rfl))),
      h _ (.inr (.inr (.inr rfl)))⟩

def allSites {P : Site → Prop} (h : Zone P) : Decidable (∀ x, P x) :=
  transfer h.forallEnv ⟨fun t x => t (push (push (fun _ => 0) x.2) x.1),fun t _ => t _⟩

def someSite {P : Site → Prop} (h : Zone P) : Decidable (∃ x, P x) :=
  transfer h.existsEnv
    ⟨fun ⟨_,t⟩ => ⟨_,t⟩,fun ⟨x,t⟩ => ⟨push (push (fun _ => 0) x.2) x.1,t⟩⟩

def exteriorSites {P : Site → Prop} (h : Zone P) :
    Decidable (∃ R : Nat, ∀ x, R < radius x → P x) := by
  have t := ((Term.atIndex 2).lt Place.current.radius).imp h
  refine transfer ((t.forallAt 1).forallAt 0).existsEnv ?_
  change (∃ ρ : Env, ∀ a b, ρ 2 < (radius (a,b) : Int) → P (a,b)) ↔ _
  constructor
  · rintro ⟨ρ,all⟩
    exact ⟨(ρ 2).toNat,fun x hx => all x.1 x.2 (by change ρ 2 < (radius x : Int); omega)⟩
  · rintro ⟨R,all⟩
    exact ⟨fun _ => R,fun a b h => all (a,b) (Int.ofNat_lt.mp h)⟩

#print axioms allSites
#print axioms someSite
#print axioms exteriorSites

end Arena.Runtime
