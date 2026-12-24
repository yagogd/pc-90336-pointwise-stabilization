import Arena.FinitePresburgerPlace

/-! Evaluation of arbitrary uniformly coded tables at symbolic points. -/

namespace Arena.Presburger

open Arena.Finite Slope Alt

variable {α : Type} [Primcodable α] {x y : α → Env → Site} {v : α → Site}
  {p q d : α → Nat} {ns : α → List Site} {h : α → Signed} {A : α → Region}
  {b : α → Field} {a : α → Input} {e : α → Env → Int}

theorem Term.clip (he : Term e) (hd : Primrec d) :
    Term (fun z ρ => clip (d z) (e z ρ)) :=
  (Term.nat hd).neg.max ((Term.nat hd).min he)

theorem Place.same (hx : Place x) (hy : Place y) (hn : Primrec ns)
    (hp : Primrec p) (hq : Primrec q) (hd : Primrec d) :
    Rel (fun z ρ => Same (ns z) (p z) (q z) (d z) (x z ρ) (y z ρ)) := by
  have t {u : α → Env → Site} (hu : Place u) :
      Term (fun z : α × Site => fun ρ => clip (d z.1) (Arena.projection z.2 (u z.1 ρ))) :=
    ((hu.comp Primrec.fst).projection Primrec.snd).clip (hd.comp Primrec.fst)
  refine (((hx.repOf hp hq).eq (hy.repOf hp hq)).and (((t hx).eq (t hy)).listAll hn)).congr ?_
  intro z ρ
  simp only [Arena.repOf,Same,Prod.mk.injEq,Int.ofNat_inj,and_assoc]

theorem Place.uniformRel (hx : Place x) (hn : Primrec ns)
    (hp : Primrec p) (hq : Primrec q) (hd : Primrec d)
    (pp : ∀ z, 0 < p z) (pq : ∀ z, 0 < q z)
    {R : α × Site → Env → Prop} (hr : Rel R)
    (hu : ∀ z ρ, Uniform (ns z) (p z) (q z) (d z) (fun y => R (z,y) ρ)) :
    Rel (fun z ρ => R (z,x z ρ) ρ) := by
  have hs : Rel (fun z : α × Site => fun ρ =>
      Same (ns z.1) (p z.1) (q z.1) (d z.1) (x z.1 ρ) z.2) :=
    (hx.comp Primrec.fst).same (Place.param Primrec.snd) (hn.comp Primrec.fst)
      (hp.comp Primrec.fst) (hq.comp Primrec.fst) (hd.comp Primrec.fst)
  refine ((hs.and hr).listAny (fortSquare_pr.comp (atlasBound_pr hn hp hq hd))).congr ?_
  intro z ρ
  constructor
  · rintro ⟨y,_,s,u⟩
    exact (hu z ρ _ _ s).mpr u
  · intro u
    obtain ⟨y,sm,s⟩ := representative (ns z) (pp z) (pq z) (d z) (x z ρ)
    exact ⟨y,(mem_fortSquare ..).mpr (by unfold Arena.radius at sm; omega),s,(hu z ρ _ _ s).mp u⟩

theorem Place.mask (hx : Place x) (hn : Primrec ns)
    (hp : Primrec p) (hq : Primrec q) (hd : Primrec d)
    (pp : ∀ z, 0 < p z) (pq : ∀ z, 0 < q z) (ha : Primrec₂ A)
    (hu : ∀ z, Uniform (ns z) (p z) (q z) (d z) (A z)) :
    Rel (fun z ρ => A z (x z ρ) = true) :=
  hx.uniformRel hn hp hq hd pp pq (R := fun z _ => A z.1 z.2 = true)
    (Rel.param (Primrec.eq.comp ha (Primrec.const true))) (fun z _ => (hu z).map (· = true))

theorem Place.read (hx : Place x) (hn : Primrec ns)
    (hp : Primrec p) (hq : Primrec q) (hd : Primrec d)
    (pp : ∀ z, 0 < p z) (pq : ∀ z, 0 < q z) (hh : Primrec₂ h)
    (hu : ∀ z, Uniform (ns z) (p z) (q z) (d z) (h z)) :
    Term (fun z ρ => h z (x z ρ)) :=
  hx.tail.uniformRel hn hp hq hd pp pq (R := fun z ρ => h z.1 z.2 = ρ 0)
    ((Expr.param hh).eq (Expr.atIndex 0)) (fun z ρ => (hu z).map (· = ρ 0))

theorem Place.field (hx : Place x) (hn : Primrec ns)
    (hp : Primrec p) (hq : Primrec q) (hd : Primrec d)
    (pp : ∀ z, 0 < p z) (pq : ∀ z, 0 < q z) (hb : Primrec₂ b)
    (hu : ∀ z, Uniform (ns z) (p z) (q z) (d z) (b z)) :
    Term (fun z ρ => (b z (x z ρ) : Int)) :=
  hx.read hn hp hq hd pp pq (h := fun z y => (b z y : Int))
    (cast_pr.comp hb) (fun z => (hu z).map Int.ofNat)

theorem Place.background (hx : Place x) (ha : Primrec a) :
    Term (fun z ρ => (background (a z) (x z ρ) : Int)) :=
  hx.field (Primrec.const []) (width_pr.comp ha) (height_pr.comp ha) (Primrec.const 0)
    (fun _ => Nat.succ_pos _) (fun _ => Nat.succ_pos _)
    (b := fun z => Arena.background (a z)) (background_pr.comp (ha.comp Primrec.fst) Primrec.snd)
    (fun z => uniform_periodic (background_axial (a z)) (Nat.succ_pos _) (Nat.succ_pos _) [] 0)

theorem Place.phase (hx : Place x) (hp : Primrec p) (hq : Primrec q)
    (pp : ∀ z, 0 < p z) (pq : ∀ z, 0 < q z) (hv : Primrec v) (hh : Primrec₂ h) :
    Term (fun z ρ => phase (p z) (q z) (v z) (h z) (x z ρ)) := by
  have tab : Primrec₂ (fun z y => h z (Arena.repOf (p z) (q z) y)) :=
    hh.comp Primrec.fst (repOf_pr (hp.comp Primrec.fst) (hq.comp Primrec.fst) Primrec.snd)
  have hu (z : α) : Uniform [] (p z) (q z) 0 (fun y => h z (Arena.repOf (p z) (q z) y)) := by
    intro w y same
    simp only [Arena.repOf,same.1,same.2.1]
  exact (hx.read (Primrec.const []) hp hq (Primrec.const 0) pp pq tab hu).add
    ((hx.cell hp hq).dot hv)

end Arena.Presburger
