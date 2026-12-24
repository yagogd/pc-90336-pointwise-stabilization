import Arena.FinitePolygonTest
import Arena.PointInnerEffective

/-! Primitive recursion for the whole polygon branch, including the
finite family of responses selected by the inner verifier. -/

namespace Arena.Finite

open Pinned

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1500000

theorem polygonReject_pr {α : Type} [Primcodable α] {b a : α → Field}
    {p q : α → Nat} {xs : α → Table} {w : α → PolygonNoCode}
    (hb : Primrec₂ b) (hp : Primrec p) (hq : Primrec q) (hx : Primrec xs)
    (ha : Primrec₂ a) (hw : Primrec w) (pp : ∀ z, 0 < p z) (pq : ∀ z, 0 < q z) :
    Primrec (fun z => polygonReject (b z) (p z) (q z) (xs z) (a z) (w z)) := by
  have data := Primrec.fst.comp hw
  have out := Primrec.fst.comp data
  have inn := Primrec.snd.comp data
  have codes := Primrec.snd.comp hw
  have hv := Primrec.fst.comp (Primrec.fst.comp out)
  have ht := Primrec.snd.comp (Primrec.fst.comp out)
  have hN := Primrec.fst.comp (Primrec.snd.comp out)
  have hc := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp out))
  have hA := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp out))
  have hn := Primrec.fst.comp (Primrec.fst.comp inn)
  have grid := Primrec.snd.comp (Primrec.fst.comp inn)
  have hP := Primrec.succ.comp (Primrec.fst.comp grid)
  have hQ := Primrec.succ.comp (Primrec.fst.comp (Primrec.snd.comp grid))
  have hD := Primrec.snd.comp (Primrec.snd.comp grid)
  have he := Primrec.fst.comp (Primrec.snd.comp inn)
  have edge := Primrec.snd.comp (Primrec.snd.comp inn)
  have hm := Primrec.fst.comp edge
  have hr := Primrec.fst.comp (Primrec.snd.comp edge)
  have hB := Primrec.snd.comp (Primrec.snd.comp edge)
  have hk := Primrec.nat_mul.comp hp hq
  have setup := setupTest_pr hb hp hq pp pq hx ha hv hk ht hN hc hA hn hP hQ hD he hm hr
    (Primrec.fst.comp codes)
  have gate := gateTest_pr hb hp hq hc he (Primrec.fst.comp (Primrec.snd.comp codes))
  have inner := innerTest_pr hb hp hq hx ha hv hk ht hN hc hA hn hP hQ hD he hm hr hB
    (Primrec.snd.comp (Primrec.snd.comp codes)) pp pq (fun _ => Nat.succ_pos _) (fun _ => Nat.succ_pos _)
  exact Primrec.and.comp setup (Primrec.and.comp gate inner)

theorem polygonNoTest_pr : Primrec₂ polygonNoTest := by
  have root : Primrec (fun z : Probe × PolygonNoCode => z.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  exact polygonReject_pr (pull background_pr root) (width_pr.comp root) (height_pr.comp root)
    (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) (pull lookup_pr (Primrec.snd.comp Primrec.fst))
    Primrec.snd (fun _ => Nat.succ_pos _) (fun _ => Nat.succ_pos _)

#print axioms polygonNoTest_pr

end Arena.Finite
