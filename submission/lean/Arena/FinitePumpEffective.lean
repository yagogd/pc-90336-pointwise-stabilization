import Arena.FinitePump
import Arena.FiniteGrowEffective
import Arena.FiniteScreen

namespace Arena.Finite

variable {α : Type} [Primcodable α] {c : α → Signed} {A : α → Region} {P : α → List Site}
  {Y v : α → Site} {r : α → Int} {t s : α → Nat}

theorem shift_pr : Primrec₂ shift :=
  (add_pr.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)).pair
    (add_pr.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))

theorem det_pr : Primrec₂ determinant :=
  sub_pr.comp (mul_pr.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
    (mul_pr.comp (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))

theorem fireAll_pr (hc : Primrec₂ c) (hA : Primrec₂ A) (hp : Primrec P) (ht : Primrec t) :
    Primrec (fun a => fireAll (c a) (A a) (P a) (t a)) :=
  growAll_pr hc hA (Primrec₂.const true) hp ht

theorem pumpTest_pr (hc : Primrec₂ c) (hA : Primrec₂ A) (hY : Primrec Y) (hr : Primrec r)
    (hv : Primrec v) (hp : Primrec P) (ht : Primrec t) (hs : Primrec s) :
    Primrec (fun a => pumpTest (c a) (A a) (Y a) (r a) (v a) (P a) (t a) (s a)) := by
  have rise := (lt_pr.comp (Primrec.const 0) (projection_pr.comp hY hv)).decide
  have ne := (Primrec.nat_lt.comp (Primrec.const 0) (Primrec.list_length.comp hp)).decide
  have seeds : Primrec₂ (fun a x => decide (x ∈ P a)) :=
    (mem_pr.comp Primrec.snd (hp.comp Primrec.fst)).decide
  have zone : Primrec₂ (fun a x => decide (r a ≤ projection (Y a) x)) :=
    (le_pr.comp (hr.comp Primrec.fst) (projection_pr.comp (hY.comp Primrec.fst) Primrec.snd)).decide
  have moved : Primrec (fun a => (P a).map (fun x => shift x (v a))) :=
    Primrec.list_map hp (shift_pr.comp Primrec.snd (hv.comp Primrec.fst))
  exact Primrec.and.comp (Primrec.and.comp (Primrec.and.comp rise ne) (fireAll_pr hc hA hp ht))
    (growAll_pr hc seeds zone moved hs)

end Arena.Finite
