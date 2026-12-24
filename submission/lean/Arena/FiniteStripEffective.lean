import Arena.FiniteStrip
import Arena.FinitePumpEffective
import Arena.FiniteOfferEffective
import Arena.FiniteAtlasEffective
import Arena.FiniteLinearCode

/-! Primitive-recursive verification of a two-sided strip certificate. -/

namespace Arena.Finite

open Alt Point

variable {α : Type} [Primcodable α] {ns : α → List Site} {p q D : α → Nat}
  {c : α → Signed} {A : α → Region} {X Y v w : α → Site} {N R : α → Nat}
  {P Q : α → List Site} {i j : α → Nat} {r : α → Int}

theorem periodTest_pr (hn : Primrec ns) (hp : Primrec p) (hq : Primrec q)
    (hd : Primrec D) (hc : Primrec₂ c) (hY : Primrec Y) (hr : Primrec r) (hv : Primrec v) :
    Primrec (fun a => periodTest (ns a) (p a) (q a) (D a) (c a) (Y a) (r a) (v a)) := by
  have large := Primrec.succ.comp (Primrec.nat_add.comp (Primrec.nat_add.comp hd
    (Primrec.nat_mul.comp (atlasSize_pr.comp hn) (radius_pr.comp hv))) (abs_pr.comp hr))
  unfold periodTest
  apply atlasAll_pr (Primrec.list_cons.comp hY hn) hp hq large
  exact (implies_pr (le_pr.comp (hr.comp Primrec.fst)
    (projection_pr.comp (hY.comp Primrec.fst) Primrec.snd))
    (le_pr.comp hc (hc.comp Primrec.fst (shift_pr.comp Primrec.snd
      (hv.comp Primrec.fst))))).decide

theorem shootTest_pr {s : α → ShootCode} (hn : Primrec ns) (hp : Primrec p)
    (hq : Primrec q) (hd : Primrec D) (hc : Primrec₂ c) (ha : Primrec₂ A) (hY : Primrec Y)
    (hs : Primrec s) :
    Primrec (fun a => shootTest (ns a) (p a) (q a) (D a) (c a) (A a) (Y a) (s a)) := by
  have h₁ := Primrec.snd.comp hs
  have h₂ := Primrec.snd.comp h₁
  have h₃ := Primrec.snd.comp h₂
  exact Primrec.and.comp
    (periodTest_pr hn hp hq hd hc hY (Primrec.fst.comp hs) (Primrec.fst.comp h₁))
    (pumpTest_pr hc ha hY (Primrec.fst.comp hs) (Primrec.fst.comp h₁)
      (Primrec.fst.comp h₂) (Primrec.fst.comp h₃) (Primrec.snd.comp h₃))

theorem clamp_pr (hc : Primrec₂ c) (hY : Primrec Y) (hN : Primrec N) :
    Primrec₂ (fun a => clamped (c a) (Y a) (N a)) :=
  Primrec.ite (Primrec.nat_le.comp
    (abs_pr.comp (projection_pr.comp (hY.comp Primrec.fst) Primrec.snd))
    (hN.comp Primrec.fst)) hc (Primrec.const 4)

theorem stripMiddle_pr (hX : Primrec X) (hY : Primrec Y) (hN : Primrec N) (hR : Primrec R) :
    Primrec (fun a => stripMiddle (X a) (Y a) (N a) (R a)) := by
  have bound := Primrec.nat_mul.comp
    (Primrec.nat_add.comp (radius_pr.comp hX) (radius_pr.comp hY)) (Primrec.nat_add.comp hN hR)
  unfold stripMiddle
  apply list_filter_pr (fortSquare_pr.comp bound)
  exact ((Primrec.nat_le.comp (abs_pr.comp
    (projection_pr.comp (hY.comp Primrec.fst) Primrec.snd)) (hN.comp Primrec.fst)).and
    (Primrec.nat_le.comp (abs_pr.comp
      (projection_pr.comp (hX.comp Primrec.fst) Primrec.snd)) (hR.comp Primrec.fst))).decide

theorem stripEnd_pr (hX : Primrec X) (hY : Primrec Y) (hN : Primrec N) (hR : Primrec R)
    (hv : Primrec v) :
    Primrec (fun a => stripEnd (X a) (Y a) (N a) (R a) (v a)) := by
  have step := projection_pr.comp hX hv
  have bound := Primrec.nat_mul.comp
    (Primrec.nat_add.comp (radius_pr.comp hX) (radius_pr.comp hY))
    (Primrec.nat_add.comp (Primrec.nat_add.comp hN hR) (abs_pr.comp step))
  unfold stripEnd
  apply list_filter_pr (fortSquare_pr.comp bound)
  have read : Primrec₂ (fun a x => projection (X a) x) :=
    projection_pr.comp (hX.comp Primrec.fst) Primrec.snd
  exact ((Primrec.nat_le.comp (abs_pr.comp
    (projection_pr.comp (hY.comp Primrec.fst) Primrec.snd)) (hN.comp Primrec.fst)).and
    ((le_pr.comp (cast_pr.comp (hR.comp Primrec.fst)) read).and
      (le_pr.comp read ((add_pr.comp (cast_pr.comp hR) step).comp Primrec.fst)))).decide

theorem sweepTest_pr (hn : Primrec ns) (hp : Primrec p) (hq : Primrec q)
    (hd : Primrec D) (hc : Primrec₂ c) (ha : Primrec₂ A) (hX : Primrec X) (hY : Primrec Y)
    (hN : Primrec N) (hR : Primrec R) (hv : Primrec v) (hP : Primrec P)
    (hi : Primrec i) (hj : Primrec j) :
    Primrec (fun a => sweepTest (ns a) (p a) (q a) (D a) (c a) (A a)
      (X a) (Y a) (N a) (R a) (v a) (P a) (i a) (j a)) := by
  have shoot := shootTest_pr (Primrec.list_cons.comp hY hn) hp hq
    (Primrec.succ.comp (Primrec.nat_add.comp hd hN)) (clamp_pr hc hY hN) ha hX
    ((cast_pr.comp hR).pair (hv.pair (hP.pair (hi.pair hj))))
  exact Primrec.and.comp (Primrec.and.comp shoot
    (Primrec.eq.comp (projection_pr.comp hY hv) (Primrec.const 0)).decide)
    (Primrec.list_all (stripEnd_pr hX hY hN hR hv)
      (mem_pr.comp Primrec.snd (hP.comp Primrec.fst)).decide)

theorem stripTest_pr {T : α → StripTimes}
    (hn : Primrec ns) (hp : Primrec p) (hq : Primrec q) (hd : Primrec D)
    (hc : Primrec₂ c) (ha : Primrec₂ A) (hX : Primrec X) (hY : Primrec Y)
    (hN : Primrec N) (hR : Primrec R) (hv : Primrec v) (hw : Primrec w)
    (hP : Primrec P) (hQ : Primrec Q) (hT : Primrec T) :
    Primrec (fun a => stripTest (ns a) (p a) (q a) (D a) (c a) (A a)
      (X a) (Y a) (N a) (R a) (v a) (w a) (P a) (Q a) (T a)) := by
  have h₁ := Primrec.snd.comp hT
  have h₂ := Primrec.snd.comp h₁
  have h₃ := Primrec.snd.comp h₂
  have det := (Primrec.eq.comp (det_pr.comp hX hY) (Primrec.const 0)).not.decide
  have rgt := sweepTest_pr hn hp hq hd hc ha hX hY hN hR hv hP
    (Primrec.fst.comp hT) (Primrec.fst.comp h₁)
  have lft := sweepTest_pr hn hp hq hd hc ha (negSite_pr.comp hX) hY hN hR hw hQ
    (Primrec.fst.comp h₂) (Primrec.fst.comp h₃)
  have mid := fireAll_pr (clamp_pr hc hY hN) ha (stripMiddle_pr hX hY hN hR)
    (Primrec.snd.comp h₃)
  exact Primrec.and.comp (Primrec.and.comp (Primrec.and.comp det rgt) lft) mid

end Arena.Finite
