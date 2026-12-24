import Arena.FiniteGrow
import Arena.FiniteClock

/-! Primitive-recursive verification of parallel finite histories for
signed closures, including a computable update domain and seeds. -/

namespace Arena.Finite

variable {α : Type} [Primcodable α] {c : α → Signed} {seed zone : α → Region}
  {z : α → Site} {zs : α → List Site} {t : α → Nat}

theorem growCount_pr (hc : Primrec₂ c) (hs : Primrec₂ seed) (hu : Primrec₂ zone) :
    Primrec₂ (fun a (e : Event) => growCount (c a) (seed a) (zone a) e.1 e.2) := by
  let rule (a : α) (v : Star) :=
    if val v = 1 ∨ zone a v.1 = true ∧ 4 ≤ c a v.1 + (arrivals v : Int) then 1 else 0
  have cr : Primrec₂ rule :=
    Primrec.ite ((Primrec.eq.comp (val_pr.comp Primrec.snd) (Primrec.const 1)).or
      ((Primrec.eq.comp (hu.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
        (Primrec.const true)).and
      (le_pr.comp (Primrec.const 4)
        (add_pr.comp (hc.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
          (cast_pr.comp (arrivals_pr.comp Primrec.snd))))))
      (Primrec.const 1) (Primrec.const 0)
  exact local_pr (u:= fun a => growCount (c a) (seed a) (zone a))
    (Primrec.cond hs (Primrec.const 1) (Primrec.const 0)) cr (fun _ _ _ => rfl)

theorem growTest_pr (hc : Primrec₂ c) (hs : Primrec₂ seed) (hu : Primrec₂ zone)
    (hz : Primrec z) (ht : Primrec t) :
    Primrec (fun a => growTest (c a) (seed a) (zone a) (z a) (t a)) :=
  (Primrec.eq.comp ((growCount_pr hc hs hu).comp Primrec.id (ht.pair hz)) (Primrec.const 1)).decide

theorem growAll_pr (hc : Primrec₂ c) (hs : Primrec₂ seed) (hu : Primrec₂ zone)
    (hz : Primrec zs) (ht : Primrec t) :
    Primrec (fun a => growAll (c a) (seed a) (zone a) (zs a) (t a)) := by
  unfold growAll
  apply Primrec.list_all hz
  exact (Primrec.eq.comp ((growCount_pr hc hs hu).comp Primrec.fst
    ((ht.comp Primrec.fst).pair Primrec.snd)) (Primrec.const 1)).decide

end Arena.Finite
