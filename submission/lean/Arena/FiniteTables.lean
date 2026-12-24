import Arena.FiniteInt
import Arena.FortSearch

/-! Quantification over bounded tables without a coding of arbitrary fields.
The program enumerates association lists.  Mapping lookup over that list
recovers the original enumeration of functions, including order and repeats. -/

namespace Arena.Finite

variable {α β : Type} [Primcodable α] [Primcodable β]

/-- Pull a family of fields back along a primitive-recursive parameter map. -/
theorem pull {u : α → Field} (hu : Primrec₂ u) {f : β → α} (hf : Primrec f) :
    Primrec₂ (fun z => u (f z)) :=
  hu.comp₂ (hf.comp₂ Primrec₂.left) Primrec₂.right

theorem weaken {u : α → Field} (hu : Primrec₂ u) :
    Primrec₂ (fun z : α × β => u z.1) :=
  pull hu Primrec.fst

theorem background_pr : Primrec₂ background := by
  unfold Primrec₂
  have xi : Primrec (fun z : Input × Site => residue z.2.1 (width z.1)) := residue_pr.comp (Primrec.fst.comp Primrec.snd) (width_pr.comp Primrec.fst)
  have yj : Primrec (fun z : Input × Site => residue z.2.2 (height z.1)) := residue_pr.comp (Primrec.snd.comp Primrec.snd) (height_pr.comp Primrec.fst)
  exact Primrec.nat_mod.comp
    ((Primrec.list_getD 0).comp
      ((Primrec.list_getD ([] : List Nat)).comp
        (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) xi) yj) (Primrec.const 4)

theorem incoming_pr {u : α → Field} (hu : Primrec₂ u) {x : α → Site} (hx : Primrec x) :
    Primrec (fun z => incoming (u z) (x z)) :=
  Primrec.nat_add.comp (Primrec.nat_add.comp
    (Primrec.nat_add.comp (hu.comp Primrec.id (east_pr.comp hx))
      (hu.comp Primrec.id (west_pr.comp hx)))
    (hu.comp Primrec.id (north_pr.comp hx)))
    (hu.comp Primrec.id (south_pr.comp hx))

theorem residuesBox_pr : Primrec₂ residuesBox := by
  unfold Primrec₂ residuesBox
  apply Primrec.list_flatMap (Primrec.list_range.comp Primrec.fst)
  unfold Primrec₂
  apply Primrec.list_map (Primrec.list_range.comp (Primrec.snd.comp Primrec.fst))
  unfold Primrec₂
  exact (cast_pr.comp (Primrec.snd.comp Primrec.fst)).pair (cast_pr.comp Primrec.snd)

theorem fortSquare_pr : Primrec fortSquare := by
  have h := Primrec.succ.comp Primrec.nat_double
  unfold fortSquare
  apply Primrec.list_flatMap (Primrec.list_range.comp h)
  unfold Primrec₂
  apply Primrec.list_map (Primrec.list_range.comp (h.comp Primrec.fst))
  unfold Primrec₂
  exact (diff_pr.comp (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.fst)).pair
    (diff_pr.comp Primrec.snd (Primrec.fst.comp Primrec.fst))

theorem repOf_pr {p q : α → Nat} (hp : Primrec p) (hq : Primrec q) {x : α → Site}
    (hx : Primrec x) : Primrec (fun z => repOf (p z) (q z) (x z)) :=
  (cast_pr.comp (residue_pr.comp (Primrec.fst.comp hx) hp)).pair
    (cast_pr.comp (residue_pr.comp (Primrec.snd.comp hx) hq))

theorem periodicLabels_pr {p q : α → Nat} (hp : Primrec p) (hq : Primrec q)
    {u : α → Field} (hu : Primrec₂ u) :
    Primrec₂ (fun z => periodicLabels (p z) (q z) (u z)) :=
  hu.comp Primrec.fst (repOf_pr (hp.comp Primrec.fst) (hq.comp Primrec.fst) Primrec.snd)

abbrev Table := List (Site × Nat)

def lookup (t : Table) : Field := fun x =>
  t.foldr (fun r k => if x = r.1 then r.2 else k) 0

def tables (L : Nat) (xs : List Site) : List Table :=
  xs.foldr (fun x ts => ts.flatMap fun t =>
    (List.range (L+1)).map fun k => (x,k)::t) [[]]

theorem lookup_pr : Primrec₂ lookup := by
  let f := fun (z : Table × Site) (r : (Site × Nat) × Nat) =>
    if z.2 = r.1.1 then r.1.2 else r.2
  have hf : Primrec₂ f :=
    Primrec.ite (Primrec.eq.comp (Primrec.snd.comp Primrec.fst)
      (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))
      (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr Primrec.fst (Primrec.const 0) hf

theorem tables_pr : Primrec₂ tables := by
  let f := fun (z : Nat × List Site) (r : Site × List Table) =>
    r.2.flatMap fun t => (List.range (z.1+1)).map fun k => (r.1,k)::t
  have hf : Primrec₂ f := by
    unfold Primrec₂ f
    apply Primrec.list_flatMap (Primrec.snd.comp Primrec.snd)
    unfold Primrec₂
    apply Primrec.list_map (Primrec.list_range.comp
      (Primrec.succ.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
    unfold Primrec₂
    exact Primrec.list_cons.comp
      ((Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))).pair Primrec.snd)
      (Primrec.snd.comp Primrec.fst)
  exact Primrec.list_foldr Primrec.snd (Primrec.const [[]]) hf

theorem tables_exact (L : Nat) (xs : List Site) :
    (tables L xs).map lookup = labelTables L xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [labelTables, ← ih]
    change ((tables L xs).flatMap (fun t =>
      (List.range (L+1)).map fun k => (x,k)::t)).map lookup = _
    rw [List.map_flatMap, List.flatMap_map]
    simp only [List.map_map, Function.comp_def]
    rfl

/-- Bounded existential quantification over association lists.
The test only needs to be primitive recursive on the encoded tables. -/
theorem anyLabel_pr {L : α → Nat} {xs : α → List Site} {test : α → Field → Bool}
    (hL : Primrec L) (hxs : Primrec xs)
    (ht : Primrec₂ (fun a t => test a (lookup t))) :
    Primrec (fun a => (labelTables (L a) (xs a)).any (test a)) := by
  refine (Primrec.list_any (tables_pr.comp hL hxs) ht).of_eq ?_
  intro a
  rw [← tables_exact, List.any_map]
  rfl

theorem allLabel_pr {L : α → Nat} {xs : α → List Site} {test : α → Field → Bool}
    (hL : Primrec L) (hxs : Primrec xs)
    (ht : Primrec₂ (fun a t => test a (lookup t))) :
    Primrec (fun a => (labelTables (L a) (xs a)).all (test a)) := by
  refine (Primrec.list_all (tables_pr.comp hL hxs) ht).of_eq ?_
  intro a
  rw [← tables_exact, List.all_map]
  rfl

end Arena.Finite
