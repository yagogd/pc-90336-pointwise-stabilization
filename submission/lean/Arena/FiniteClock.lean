import Arena.FiniteTables
import Arena.Pins
import Arena.TorusEffective

/-! Primitive recursion for observations of the actual infinite-plane clock.
The recursion rank is the observation time. No finite-domain boundary and
no computability instance for infinite fields is used. -/

namespace Arena.Finite
variable {α : Type} [Primcodable α]

abbrev Event := Nat × Site
abbrev Star := Site × List Nat

def dependencies (e : Event) : List Event :=
  if e.1 = 0 then []
  else [(e.1-1,e.2),(e.1-1,E e.2),(e.1-1,W e.2),(e.1-1,N e.2),(e.1-1,S e.2)]

theorem dependencies_pr : Primrec dependencies := by
  let h (x : Site → Site) := fun e : Event => (e.1-1,x e.2)
  have pair (x : Site → Site) (hx : Primrec x) : Primrec (h x) :=
    (Primrec.nat_sub.comp Primrec.fst (Primrec.const 1)).pair (hx.comp Primrec.snd)
  have cs := Primrec.list_cons.comp (pair _ south_pr) (Primrec.const [])
  have cn := Primrec.list_cons.comp (pair _ north_pr) cs
  have cw := Primrec.list_cons.comp (pair _ west_pr) cn
  have ce := Primrec.list_cons.comp (pair _ east_pr) cw
  have c := Primrec.list_cons.comp (pair _ Primrec.id) ce
  unfold dependencies
  exact Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 0)) (Primrec.const []) c

def readStar (v : Field) (x : Site) : Star := (x, [v x,v (E x),v (W x),v (N x),v (S x)])

/-- Generic primitive recursion by physical stars. The rule reads a
five-entry list; its behaviour on malformed lists is immaterial. -/
theorem local_pr {u : α → Nat → Field}
    {rule : α → Star → Nat}
    (init : Primrec₂ (fun a => u a 0)) (cr : Primrec₂ rule)
    (step : ∀ a t x, rule a (readStar (u a t) x) = u a (t+1) x) :
    Primrec₂ (fun a (e : Event) => u a e.1 e.2) := by
  let g (a : α) (s : Event × List Nat) :=
    some (if s.1.1 = 0 then u a 0 s.1.2 else rule a (s.1.2,s.2))
  have cg : Primrec₂ g :=
    Primrec.option_some.comp (Primrec.ite
      (Primrec.eq.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)) (Primrec.const 0))
      (init.comp Primrec.fst (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
      (cr.comp Primrec.fst
        ((Primrec.snd.comp (Primrec.fst.comp Primrec.snd)).pair (Primrec.snd.comp Primrec.snd))))
  refine Primrec.nat_omega_rec (fun a (e : Event) => u a e.1 e.2)
    (m := fun _ (e : Event) => e.1) (l := fun _ => dependencies)
    (Primrec.fst.comp Primrec.snd) (dependencies_pr.comp Primrec.snd) cg ?_ ?_
  · intro a e v hv
    unfold dependencies at hv
    split at hv
    · contradiction
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl <;> dsimp only <;> omega
  · rintro a ⟨(_|t),x⟩
    · rfl
    · exact congrArg some (step a t x)

theorem local_at {u : α → Nat → Field}
    (h : Primrec₂ (fun a (e : Event) => u a e.1 e.2)) {t : α → Nat} {x : α → Site}
    (ht : Primrec t) (hx : Primrec x) : Primrec (fun a => u a (t a) (x a)) :=
  h.comp Primrec.id (ht.pair hx)

def val (s : Star) : Nat := s.2.getD 0 0
def arrivals (s : Star) : Nat :=
  s.2.getD 1 0 + s.2.getD 2 0 + s.2.getD 3 0 + s.2.getD 4 0

theorem val_pr : Primrec val :=
  (Primrec.list_getD 0).comp Primrec.snd (Primrec.const 0)

theorem arrivals_pr : Primrec arrivals := by
  have v (k : Nat) : Primrec (fun s : Star => s.2.getD k 0) :=
    (Primrec.list_getD 0).comp Primrec.snd (Primrec.const k)
  exact Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp (v 1) (v 2))
    (v 3)) (v 4)

def repair (b : Field) (s : Star) : Nat :=
  if 4 * val s + 4 ≤ b s.1 + arrivals s then val s + 1 else val s

theorem repair_pr {b : α → Field} (hb : Primrec₂ b) :
    Primrec₂ (fun a => repair (b a)) := by
  exact Primrec.ite (Primrec.nat_le.comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4)
      (val_pr.comp Primrec.snd)) (Primrec.const 4))
    (Primrec.nat_add.comp (hb.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (arrivals_pr.comp Primrec.snd)))
    (Primrec.succ.comp (val_pr.comp Primrec.snd)) (val_pr.comp Primrec.snd)

theorem count_pr {b : α → Field} (hb : Primrec₂ b) :
    Primrec₂ (fun a (e : Event) => count (b a) e.1 e.2) :=
  local_pr (u := fun a => count (b a)) (Primrec₂.const 0) (repair_pr hb) (fun _ _ _ => rfl)

theorem relax_pr {b g : α → Field} (hb : Primrec₂ b) (hg : Primrec₂ g) :
    Primrec₂ (fun a (e : Event) => relax (b a) (g a) e.1 e.2) :=
  local_pr (u := fun a => relax (b a) (g a)) hg (repair_pr hb) (fun _ _ _ => rfl)

theorem pin_pr {s : α → Site} {n : α → Nat} (hs : Primrec s) (hn : Primrec n) :
    Primrec₂ (fun a => pin (s a) (n a)) :=
  Primrec.ite (Primrec.eq.comp Primrec.snd (hs.comp Primrec.fst))
    (hn.comp Primrec.fst) (Primrec.const 0)

theorem mem_pr {β : Type} [Primcodable β] [DecidableEq β] :
    PrimrecRel (fun x : β => fun xs : List β => x ∈ xs) := by
  apply Primrec₂.primrecRel
  unfold Primrec₂
  refine (Primrec.list_any Primrec.snd
    (Primrec.eq.comp₂ (Primrec.fst.comp₂ Primrec₂.left) Primrec₂.right).decide).of_eq ?_
  rintro ⟨x,xs⟩
  apply Bool.eq_iff_iff.mpr
  simp

theorem binary_pr {b : α → Field} {s : α → List Site} (hb : Primrec₂ b) (hs : Primrec s) :
    Primrec₂ (fun a (e : Event) => binary (b a) (s a) e.1 e.2) := by
  let rule (a : α) (v : Star) :=
    if val v = 1 ∨ 4 ≤ b a v.1 + arrivals v then 1 else 0
  have cr : Primrec₂ rule :=
    Primrec.ite ((Primrec.eq.comp (val_pr.comp Primrec.snd) (Primrec.const 1)).or
      (Primrec.nat_le.comp (Primrec.const 4)
        (Primrec.nat_add.comp (hb.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
          (arrivals_pr.comp Primrec.snd)))) (Primrec.const 1) (Primrec.const 0)
  exact local_pr (u := fun a => binary (b a) (s a))
    (Primrec.ite (mem_pr.comp Primrec.snd (hs.comp Primrec.fst))
      (Primrec.const 1) (Primrec.const 0)) cr (fun _ _ _ => rfl)

/-- Addition is by physical site, retaining repetitions. -/
theorem deposit_pr {b : α → Field} {xs : α → List (Site × Nat)}
    (hb : Primrec₂ b) (hs : Primrec xs) : Primrec₂ (fun a => deposit (b a) (xs a)) := by
  let f (z : α × Site) (p : (Site × Nat) × Nat) :=
    p.2 + if z.2 = p.1.1 then p.1.2 else 0
  have hf : Primrec₂ f := Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd)
    (Primrec.ite (Primrec.eq.comp (Primrec.snd.comp Primrec.fst)
      (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))
      (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)) (Primrec.const 0))
  refine (Primrec.list_foldr (hs.comp Primrec.fst) hb hf).of_eq ?_
  rintro ⟨a,x⟩
  dsimp only
  induction xs a with
  | nil => rfl
  | cons r rs ih =>
    rw [List.foldr_cons, ih]
    rfl

theorem raw_pr : Primrec₂ Torus.raw := by
  unfold Primrec₂
  exact (Primrec.list_getD 0).comp
    ((Primrec.list_getD ([] : List Nat)).comp
      (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
      (residue_pr.comp (Primrec.fst.comp Primrec.snd) (width_pr.comp Primrec.fst)))
    (residue_pr.comp (Primrec.snd.comp Primrec.snd) (height_pr.comp Primrec.fst))

end Arena.Finite

namespace Arena.Torus

def queryCount (z : Query) (e : Finite.Event) : Nat :=
  count (deposit (raw z.1) z.2) e.1 e.2

theorem queryCount_primrec : Primrec₂ queryCount :=
  Finite.count_pr (Finite.deposit_pr (Finite.weaken Finite.raw_pr) Primrec.snd)

def trial (z : Query) (k t : Nat) : Bool := decide (queryCount z (t,O) ≤ k)

theorem trial_primrec : Primrec₂ (fun z (r : Nat × Nat) => trial z r.1 r.2) :=
  (Primrec.nat_le.comp₂
    (queryCount_primrec.comp₂ Primrec₂.left
      (Primrec₂.pair.comp₂ (Primrec.snd.comp₂ Primrec₂.right) (Primrec₂.const O)))
    (Primrec.fst.comp₂ Primrec₂.right)).decide

/-- Only the inner matrix is primitive recursive. -/
theorem trial_iff (z : Query) :
    (¬ InfiniteAt (deposit (raw z.1) z.2) O) ↔ ∃ k, ∀ t, trial z k t = true := by
  constructor
  · intro h
    obtain ⟨n,hn⟩ := bound_exists h
    exact ⟨queryCount z (n,O),fun t => decide_eq_true (hn t)⟩
  · rintro ⟨k,h⟩ hInf
    obtain ⟨t,ht⟩ := hInf (k+1)
    have hk : count (deposit (raw z.1) z.2) t O ≤ k := of_decide_eq_true (h t)
    omega

end Arena.Torus
