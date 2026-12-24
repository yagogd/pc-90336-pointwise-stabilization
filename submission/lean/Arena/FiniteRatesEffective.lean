import Arena.FiniteRates
import Arena.FinitePassEffective

/-! Primitive recursion for a finite set of rational rates covering all
locked marks up to a specified effective bound. -/

namespace Arena.Finite

open Slope

variable {α : Type} [Primcodable α] {p q R B : α → Nat} {t : α → Site}

theorem rateLimit_pr (hp : Primrec p) (hq : Primrec q) (ht : Primrec t) (hR : Primrec R) :
    Primrec (fun z => rateLimit (p z) (q z) (t z) (R z)) :=
  limit_pr hp hq (Primrec.nat_mul.comp hR (radius_pr.comp (normal_pr.comp ht)))

theorem directionRows_pr : Primrec₂ directionRows :=
  Primrec.list_append.comp
    (roomRows_pr Primrec.fst (Primrec.const (-1)) (Primrec.const 0) (Primrec.const 1))
    (Primrec.list_cons.comp (Linear.le_pr.comp (Primrec.const (Linear.var 2))
      (Linear.const_pr.comp (cast_pr.comp Primrec.snd))) (Primrec.const []))

theorem edgeRows_pr {e : α → Edge} {a : α → Int} {tight : α → Bool}
    (hp : Primrec p) (hq : Primrec q) (he : Primrec e) (ha : Primrec a) (ht : Primrec tight) :
    Primrec (fun z => edgeRows (p z) (q z) (e z) (a z) (tight z)) := by
  have diff := Linear.sub_pr.comp (levelForm_pr hp hq (Primrec.snd.comp he))
    (levelForm_pr hp hq (Primrec.fst.comp he))
  have c := Linear.const_pr.comp ha
  exact Primrec.cond ht (Linear.eq_pr.comp c diff)
    (Primrec.list_cons.comp (Linear.le_pr.comp c diff) (Primrec.const []))

theorem options_pr {e : α → Edge} (hp : Primrec p) (hq : Primrec q)
    (hb : Primrec B) (he : Primrec e) :
    Primrec (fun z => options (p z) (q z) (B z) (e z)) := by
  have count := Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) hb)
  unfold options
  apply Primrec.list_flatMap (Primrec.list_range.comp count)
  unfold Primrec₂
  have rows (s : Bool) : Primrec (fun z : α × Nat =>
      edgeRows (p z.1) (q z.1) (e z.1) ((z.2:Int)-B z.1) s) :=
    edgeRows_pr (hp.comp Primrec.fst) (hq.comp Primrec.fst) (he.comp Primrec.fst)
      (diff_pr.comp Primrec.snd (hb.comp Primrec.fst)) (Primrec.const s)
  exact Primrec.list_cons.comp (rows false) (Primrec.list_cons.comp (rows true) (Primrec.const []))

theorem combinations_pr {es : α → List Edge} (hp : Primrec p) (hq : Primrec q)
    (hb : Primrec B) (ht : Primrec t) (hR : Primrec R) (he : Primrec es) :
    Primrec (fun z => combinations (p z) (q z) (B z) (t z) (R z) (es z)) := by
  let step := fun (z : α) (a : Edge × List Linear.System) =>
    (options (p z) (q z) (B z) a.1).flatMap (fun s => a.2.map (fun r => s ++ r))
  have h : Primrec₂ step := by
    unfold Primrec₂ step
    apply Primrec.list_flatMap (options_pr (hp.comp Primrec.fst) (hq.comp Primrec.fst)
      (hb.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
    unfold Primrec₂
    apply Primrec.list_map (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
    exact Primrec.list_append.comp (Primrec.snd.comp Primrec.fst) Primrec.snd
  exact Primrec.list_foldr he
    (Primrec.list_cons.comp (directionRows_pr.comp ht hR) (Primrec.const [])) h

theorem rateCandidate_pr : Primrec₂ rateCandidate := by
  have w : Primrec (fun z : Nat × Linear.System => Linear.build z.2) :=
    Linear.build_pr.comp Primrec.snd
  have a := Linear.read_pr.comp (Primrec.snd.comp w) (Primrec.const 2)
  have k := Primrec.fst.comp w
  exact Primrec.ite ((lt_pr.comp (Primrec.const 0) k).and
    ((le_pr.comp (Primrec.const 0) a).and
      (le_pr.comp a (mul_pr.comp k (cast_pr.comp Primrec.fst))))) (a.pair k) (Primrec.const (0,1))

theorem rateList_pr (hp : Primrec p) (hq : Primrec q) (ht : Primrec t) (hR : Primrec R) :
    Primrec (fun z => rateList (p z) (q z) (t z) (R z)) := by
  unfold rateList
  apply Primrec.list_cons.comp (Primrec.const (0,1))
  apply Primrec.list_map (combinations_pr hp hq (rateLimit_pr hp hq ht hR) ht hR
    (edges_pr.comp hp hq))
  exact rateCandidate_pr.comp (hR.comp Primrec.fst) Primrec.snd

end Arena.Finite
