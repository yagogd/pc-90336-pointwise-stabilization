import Arena.FiniteClock
import Arena.FiniteSearch
import Arena.FiniteScreen
import Arena.FinitePatch

/-! Effective PC decision on the point class. A positive certificate
is a finite modification of a periodic upper solution. A negative one
is a physical clock observation exceeding the certified uniform bound. -/

namespace Arena.Finite

open Arena.Torus

variable {α : Type} [Primcodable α]

theorem keys_pr : Primrec (fun tab : Table => tab.map Prod.fst) :=
  Primrec.list_map Primrec.id (Primrec.fst.comp₂ Primrec₂.right)

theorem overlay_pr {v : α → Field} {u : α → Table} (hv : Primrec₂ v) (hu : Primrec u) :
    Primrec₂ (fun a => overlay (v a) (u a)) :=
  Primrec.ite (mem_pr.comp Primrec.snd (keys_pr.comp (hu.comp Primrec.fst)))
    (lookup_pr.comp (hu.comp Primrec.fst) Primrec.snd) hv

theorem affected_pr : Primrec₂ affected := by
  let f (x : Site) := [x,E x,W x,N x,S x]
  have hf : Primrec f := Primrec.list_cons.comp Primrec.id
    (Primrec.list_cons.comp east_pr (Primrec.list_cons.comp west_pr
      (Primrec.list_cons.comp north_pr (Primrec.list_cons.comp south_pr (Primrec.const [])))))
  exact Primrec.list_append.comp (keys_pr.comp Primrec.fst)
    (Primrec.list_flatMap (keys_pr.comp Primrec.snd) (hf.comp₂ Primrec₂.right))

theorem check_pr {b v : α → Field} {s : α → List Site} (hb : Primrec₂ b) (hv : Primrec₂ v)
    (hs : Primrec s) : Primrec (fun a => check (b a) (v a) (s a)) := by
  unfold check
  apply Primrec.list_all hs
  unfold Primrec₂
  exact (Primrec.nat_le.comp
    (Primrec.nat_add.comp hb (incoming_pr (weaken hv) Primrec.snd))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) hv) (Primrec.const 3))).decide

theorem tile_pr {p q : α → Nat} {t : α → Table}
    (hp : Primrec p) (hq : Primrec q) (ht : Primrec t) :
    Primrec₂ (fun a => tile (p a) (q a) (t a)) :=
  periodicLabels_pr hp hq (pull lookup_pr ht)

theorem patchTest_pr {b : α → Field} {p q : α → Nat} {xs : α → Table} {cert : α → Table × Table}
    (hb : Primrec₂ b) (hp : Primrec p) (hq : Primrec q)
    (hs : Primrec xs) (hc : Primrec cert) :
    Primrec (fun a => patchTest (b a) (p a) (q a) (xs a) (cert a)) := by
  have v := tile_pr hp hq (Primrec.fst.comp hc)
  have w := overlay_pr v (Primrec.snd.comp hc)
  exact Primrec.and.comp (check_pr hb v (residuesBox_pr.comp hp hq))
    (check_pr (deposit_pr hb hs) w (affected_pr.comp hs (Primrec.snd.comp hc)))

theorem localRange_pr : Primrec₂ localRange := by
  unfold Primrec₂
  exact Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_mul.comp labelScale_pr
    (Primrec.nat_mul.comp labelScale_pr (Primrec.succ.comp (Primrec.nat_double.comp dirRadius_pr))))

theorem fortRadius_pr : Primrec₂ fortRadius :=
  Primrec.nat_mul.comp₂
    (Primrec.nat_mul.comp₂ (Primrec.nat_double.comp₂ labelScale_pr) dirRadius_pr) localRange_pr

theorem fortBound_pr : Primrec₂ fortBound :=
  toll_pr.comp₂ (Primrec.nat_add.comp₂ (Primrec.nat_add.comp₂
    (Primrec.nat_double.comp₂ fortRadius_pr) Primrec₂.left) Primrec₂.right) (Primrec₂.const 0)

def cap (a : Input) := fortBound (width a) (height a) + toll (width a + height a) 0

theorem cap_pr : Primrec cap :=
  Primrec.nat_add.comp (fortBound_pr.comp width_pr height_pr)
    (toll_pr.comp (Primrec.nat_add.comp width_pr height_pr) (Primrec.const 0))

def patchYes (z : Query) (cert : Table × Table) : Bool :=
  patchTest (background z.1) (width z.1) (height z.1) z.2 cert

def overshoot (z : Query) (k t : Nat) : Bool :=
  decide (k < count (deposit (background z.1) z.2) t O)

theorem patchYes_pr : Primrec₂ patchYes :=
  patchTest_pr (weaken (weaken background_pr))
    (width_pr.comp (Primrec.fst.comp Primrec.fst))
    (height_pr.comp (Primrec.fst.comp Primrec.fst))
    (Primrec.snd.comp Primrec.fst) Primrec.snd

theorem overshoot_pr : Primrec₂ (fun z (r : Nat × Nat) => overshoot z r.1 r.2) := by
  have obs : Primrec₂ (fun z : Query => fun e : Event =>
      count (deposit (background z.1) z.2) e.1 e.2) :=
    count_pr (deposit_pr (weaken background_pr) Primrec.snd)
  exact (Primrec.nat_lt.comp₂
    (Primrec.fst.comp₂ Primrec₂.right)
    (obs.comp₂ Primrec₂.left
      (Primrec₂.pair.comp₂ (Primrec.snd.comp₂ Primrec₂.right) (Primrec₂.const O)))).decide

/-- Two reusable sufficient obligations on a computable guard:
support of a periodic certificate in the finite branch, and a computable
upper bound on the origin count in that same branch. -/
theorem pc_from_patches {guard : Query → Bool} {bound : Query → Nat}
    (hg : Computable guard) (hB : Computable bound)
    (yes : ∀ z, guard z = true → ¬ InfiniteAt (deposit (background z.1) z.2) O →
      HasPatch (background z.1) (width z.1) (height z.1) z.2)
    (no : ∀ z, guard z = true → ¬ InfiniteAt (deposit (background z.1) z.2) O →
      ∀ t, count (deposit (background z.1) z.2) t O ≤ bound z) :
    ∃ d : Query → Bool, Computable d ∧ ∀ z, guard z = true →
      (d z = true ↔ ¬ InfiniteAt (deposit (background z.1) z.2) O) := by
  have cp : Computable (fun z : Query × Nat => (bound z.1,z.2)) :=
    (hB.comp Computable.fst).pair Computable.snd
  have obs : Computable₂ (fun z : Query => fun r : Nat × Nat => overshoot z r.1 r.2) :=
    overshoot_pr.to_comp
  have pairObs := obs.comp (show Computable (@Prod.fst Query Nat) from Computable.fst) cp
  have cn : Computable₂ (fun z t => overshoot z (bound z) t) := pairObs
  refine decideByCertificatesOn (P := fun z : Query =>
    ¬ InfiniteAt (deposit (background z.1) z.2) O) (yes := patchYes)
    (no := fun z t => overshoot z (bound z) t)
    hg (Primrec₂.to_comp patchYes_pr) cn ?_ ?_
  · intro z g
    unfold patchYes
    rw [patchTest_iff (background_axial z.1) (Nat.succ_pos _) (Nat.succ_pos _)]
    exact ⟨yes z g,HasPatch.survives⟩
  · intro z g
    constructor
    · intro h
      have inf := Classical.byContradiction h
      obtain ⟨t,ht⟩ := inf (bound z + 1)
      exact ⟨t,decide_eq_true ht⟩
    · rintro ⟨t,ht⟩ h
      exact Nat.not_lt_of_ge (no z g h t) (of_decide_eq_true ht)

theorem pointPC :
    ∃ d : Query → Bool, Computable d ∧ ∀ z, pointTest z.1 = true →
      (d z = true ↔ ¬ InfiniteAt (deposit (background z.1) z.2) O) := by
  apply pc_from_patches (guard := fun z => pointTest z.1) (bound := fun z => cap z.1)
    (pointTest_primrec.comp Primrec.fst).to_comp (cap_pr.comp Primrec.fst).to_comp
  · intro z pass
    exact patch_of_representative (background_axial z.1) (Nat.succ_pos _) (Nat.succ_pos _)
      ((pointTest_spec _).mp pass)
  · intro z pass hn t
    exact (pointTest_sound pass).1.uniform _ (deposit_le _ _) (fun h => hn (h O)) O t

end Arena.Finite
