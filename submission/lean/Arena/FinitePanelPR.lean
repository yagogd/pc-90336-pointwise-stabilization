import Arena.FinitePanelCheck
import Arena.FinitePanelSteps
import Arena.FiniteJumpEffective
import Arena.FiniteEscapeEffective
import Arena.FinitePinsTestEffective

/-! Primitive-recursive verification of the plain and wall alternatives. -/

namespace Arena.Finite.PanelVerify

open Pinned Point Slope Presburger

set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000

variable {α : Type} [Primcodable α] {b c : α → Field} {p q B d N R : α → Nat}
  {X Y v : α → Site} {M L : α → Int} {f H : α → Signed} {e : α → Panel}

theorem cond_pr {a : α → Bool} {P Q : α → Prop}
    (ha : Primrec a) (hp : PrimrecPred P) (hq : PrimrecPred Q) :
    PrimrecPred (fun z => if a z then P z else Q z) := by
  have t := Primrec.eq.comp ha (Primrec.const true)
  exact ((t.and hp).or (t.not.and hq)).of_eq (fun z => by cases a z <;> simp)

theorem arm_pr (hp : Primrec p) (hq : Primrec q) (hY : Primrec Y) :
    Primrec (fun z => armBudget (p z) (q z) (Y z)) :=
  Primrec.nat_mul.comp (Primrec.succ.comp (Primrec.list_length.comp (residuesBox_pr.comp hp hq)))
    (Primrec.succ.comp (radius_pr.comp hY))

theorem jump_pr {w : α → JumpWitness} (hb : Primrec₂ b) (hp : Primrec p) (hq : Primrec q)
    (hv : Primrec v) (hX : Primrec X) (hY : Primrec Y) (hd : Primrec d) (hw : Primrec w) :
    PrimrecPred (fun z => jump (b z) (p z) (q z) (v z) (X z) (Y z) (d z) (w z)) := by
  have hf := readQuad_pr hp hq (Primrec.fst.comp hw)
  have hi := Primrec.fst.comp (Primrec.snd.comp hw)
  have hn := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hw))
  have hD := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hw))
  have geo : Alt.Face.GeometryPR (fun z => readQuad (p z) (q z) (w z).1) :=
    ⟨hf.p,hf.q,hf.t,hf.s⟩
  have grid := (Primrec.eq.comp hf.p hp).and (Primrec.eq.comp hf.q hq)
  have rim := (Primrec.eq.comp (dot_pr.comp hv hf.t) hf.m).and
    (Primrec.eq.comp (dot_pr.comp hv hf.s) (endRate_pr hf hi))
  have sign := cond_pr hi (lt_pr.comp (Primrec.const 0) hf.hi) (lt_pr.comp hf.lo (Primrec.const 0))
  have axis := Primrec.eq.comp hX (faceAxis_pr hf hi)
  have pos := lt_pr.comp (Primrec.const 0) (dot_pr.comp hY (geo.lattice_pr hf.t))
  have u := times_pr.comp hn (geo.lattice_pr hf.s)
  have size := Primrec.eq.comp hd (abs_pr.comp (projection_pr.comp hX u))
  have good := Primrec.eq.comp (Alt.Face.jumpTest_pr geo hb hD u
    (mul_pr.comp hn (endRate_pr hf hi))) (Primrec.const true)
  exact grid.and (rim.and ((Primrec.eq.comp hf.m (Primrec.const 0)).and
    (sign.and (axis.and (pos.and (size.and good))))))

theorem way_pr (hc : Primrec₂ c) (hp : Primrec p) (hq : Primrec q) (hf : Height f)
    (hX : Primrec X) (hY : Primrec Y) (hB : Primrec B) :
    PrimrecPred (fun z => way (c z) (p z) (q z) (f z) (X z) (Y z) (B z)) := by
  have strip := Primrec.eq.comp (stripAllTest_pr hc hp hq (negSite_pr.comp hX) hY hB)
    (Primrec.const true)
  have cx := coercive_pr (H:=f) hX hY hf hX
  have cy := coercive_pr (H:=f) hX hY hf hY
  have nx := (Primrec.eq.comp (fullFrontTest_pr hc hp hq hX) (Primrec.const true)).not
  have ny := (Primrec.eq.comp (fullFrontTest_pr hc hp hq hY) (Primrec.const true)).not
  have no (u : Bool) := (Primrec.eq.comp (offerTest_pr hc hp hq hX hY (Primrec.const u))
    (Primrec.const true)).not
  exact strip.or ((cx.and ((no true).and (cy.or nx))).or (cy.and (ny.and (no false))))

theorem plain_pr {w : α → PlainWitness} (hc : Primrec₂ c) (hp : Primrec p) (hq : Primrec q)
    (hh : Height H) (hN : Primrec N) (he : PanelPR e) (hf : Height (fun z => (e z).f))
    (hM : Primrec M) (hL : Primrec L) (hR : Primrec R) (hw : Primrec w) :
    PrimrecPred (fun z => plain (c z) (p z) (q z) (H z) (N z) (e z)
      (M z) (L z) (R z) (w z)) := by
  have hB := Primrec.fst.comp hw
  have hC := Primrec.fst.comp (Primrec.snd.comp hw)
  have hn := Primrec.snd.comp (Primrec.snd.comp hw)
  have rx := cast_pr.comp (radius_pr.comp he.X)
  have ry := cast_pr.comp (radius_pr.comp he.Y)
  have j := add_pr.comp (add_pr.comp hM ry) (Primrec.const 1)
  have cost := add_pr.comp (add_pr.comp hL (cast_pr.comp (arm_pr hp hq he.Y)))
    (cast_pr.comp (arm_pr hp hq he.X))
  have total := add_pr.comp (add_pr.comp (add_pr.comp (add_pr.comp cost ry) rx)
    (cast_pr.comp hB)) (cast_pr.comp hC)
  have box : PrimrecPred (fun z => ∀ x, H z x < (e z).f x + (e z).m →
      projection (e z).X x ≤ M z ∧ projection (e z).Y x ≤ M z) := by
    apply allSites
    have x := Place.current (α:=α)
    exact (hh.lt (hf.add (Term.param he.m))).imp
      (((x.projection he.X).le (Term.param hM)).and ((x.projection he.Y).le (Term.param hM)))
  have left := way_pr hc hp hq hf he.X he.Y hB
  have right := way_pr hc hp hq hf he.Y he.X hC
  have cross := crossStep_pr hh hf he.m he.X he.Y he.i j hL hn
  exact left.and (right.and (box.and (cross.and ((le_pr.comp (cast_pr.comp hR) hM).and
    (le_pr.comp total (cast_pr.comp hN))))))

theorem wall_pr {w : α → WallWitness} (hb : Primrec₂ b) (hc : Primrec₂ c)
    (hp : Primrec p) (hq : Primrec q) (hh : Height H) (hN : Primrec N)
    (he : PanelPR e) (hf : Height (fun z => (e z).f))
    (hM : Primrec M) (hL : Primrec L) (hR : Primrec R) (hw : Primrec w) :
    PrimrecPred (fun z => wall (b z) (c z) (p z) (q z) (H z) (N z) (e z)
      (M z) (L z) (R z) (w z)) := by
  have hx := Primrec.fst.comp (Primrec.fst.comp hw)
  have hy := Primrec.snd.comp (Primrec.fst.comp hw)
  have t := Primrec.fst.comp (Primrec.snd.comp hw)
  have hd := Primrec.fst.comp t
  have hn := Primrec.fst.comp (Primrec.snd.comp t)
  have hk := Primrec.snd.comp (Primrec.snd.comp t)
  have u := (Primrec.eq.comp (offerTest_pr hc hp hq he.X he.Y hx) (Primrec.const true)).not
  have v := (Primrec.eq.comp (offerTest_pr hc hp hq he.Y he.X hy) (Primrec.const true)).not
  have clear := implies_pr (Primrec.eq.comp hy (Primrec.const false))
    (Primrec.eq.comp (fullFrontTest_pr hc hp hq he.X) (Primrec.const true)).not
  have coerc := coercive_pr (H:=fun z => (e z).f) he.X he.Y hf he.X
  have jump' := jump_pr hb hp hq he.v he.X he.Y hd (Primrec.snd.comp (Primrec.snd.comp hw))
  have drain := drainStep_pr hh hf he.m he.X he.Y hM hn
  have j := add_pr.comp (add_pr.comp hM (cast_pr.comp (radius_pr.comp he.Y))) (Primrec.const 1)
  have spill := spillStep_pr hh hf he.m he.X he.Y he.i j hL hk
  have size := le_pr.comp (add_pr.comp (cast_pr.comp hR) (cast_pr.comp hd)) hM
  have cost := add_pr.comp (add_pr.comp hL (cast_pr.comp (arm_pr hp hq he.Y)))
    (cast_pr.comp (arm_pr hp hq he.X))
  exact u.and (v.and (clear.and (coerc.and (jump'.and (drain.and (spill.and
    (size.and (le_pr.comp cost (cast_pr.comp hN)))))))))

end Arena.Finite.PanelVerify
