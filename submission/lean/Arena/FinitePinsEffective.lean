import Arena.FinitePinsOracle
import Arena.FiniteProfile
import Arena.FiniteResidual

/-! Uniform reduction to fixed pin questions, restricted to the explosive
backgrounds not settled by the initial screen. The deciding algorithm
first searches for a failing one-site instance. No bound used by that
search is supplied by classical choice. -/

namespace Arena.Finite

open Torus Slope

abbrev Probe := Query × Table

def ResidualExplosive (a : Input) : Prop :=
  screen a = none ∧ Explosive (background a)

def Eligible (z : Probe) := ResidualExplosive z.1.1

def Possible (z : Probe) : Prop := PinPossible (background z.1.1) z.1.2 (lookup z.2)

def PinDecision : Prop :=
  ∃ eval : Probe → Bool, Computable eval ∧
    ∀ z, Eligible z → (eval z = true ↔ Possible z)

theorem sumNat_pr : Primrec (List.sum (α:=Nat)) := by
  let step := fun (_ : List Nat) (r : Nat × Nat) => r.1 + r.2
  have hs : Primrec₂ step :=
    Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  refine (Primrec.list_foldr Primrec.id (Primrec.const 0) hs).of_eq ?_
  intro xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.sum_cons]
    exact congrArg (x+·) ih

theorem sources_pr : Primrec sources :=
  Primrec.list_cons.comp (Primrec.const O) keys_pr

theorem sourceRadius_pr : Primrec sourceRadius :=
  sumNat_pr.comp (Primrec.list_map Primrec.id
    (radius_pr.comp (Primrec.fst.comp Primrec.snd)))

theorem residualGuard (lev : LevineProblem) :
    ∃ guard : Input → Bool, Computable guard ∧
      ∀ a, guard a = true ↔ ResidualExplosive a := by
  obtain ⟨d,hd,correct⟩ := lev
  refine ⟨fun a => (!(screen a).isSome) && d a,Primrec.and.to_comp.comp
    (Primrec.not.comp (Primrec.option_isSome.comp screen_primrec)).to_comp hd,?_⟩
  intro a
  simp only [ResidualExplosive,Bool.and_eq_true,correct a,wordExplosive_iff]
  cases screen a <;> simp

theorem pinDecision_of_certificates {α β : Type} [Primcodable α] [Primcodable β]
    (lev : LevineProblem) {yes : Probe → α → Bool} {no : Probe → β → Bool}
    (hy : Computable₂ yes) (hn : Computable₂ no)
    (sy : ∀ z, Eligible z → (Possible z ↔ ∃ w, yes z w = true))
    (sn : ∀ z, Eligible z → (¬ Possible z ↔ ∃ w, no z w = true)) : PinDecision := by
  obtain ⟨guard,hg,ok⟩ := residualGuard lev
  have c : Computable (fun z : Probe => guard z.1.1) :=
    hg.comp (Computable.fst.comp Computable.fst)
  obtain ⟨d,hd,spec⟩ := decideByCertificatesOn c hy hn
    (P:=Possible) (fun z h => sy z ((ok _).mp h)) (fun z h => sn z ((ok _).mp h))
  exact ⟨d,hd,fun z h => spec z ((ok _).mpr h)⟩

def oneSite (a : Input) (m : Nat) : Probe := ((a,[(O,m)]),[])

theorem oneSite_pr : Primrec₂ oneSite :=
  (Primrec.fst.pair (Primrec.list_cons.comp ((Primrec.const O).pair Primrec.snd)
    (Primrec.const []))).pair (Primrec.const [])

theorem oneSite_iff (a : Input) (m : Nat) :
    Possible (oneSite a m) ↔ ¬ Explodes (add (background a) O m) := single_pin _ _

theorem PinDecision.gradient (pins : PinDecision) (lev : LevineProblem) :
    ∃ D : Input → Nat, Computable D ∧
      ∀ a, ResidualExplosive a → GradientBound (background a) (D a) := by
  obtain ⟨eval,he,ok⟩ := pins
  obtain ⟨guard,hg,guard_ok⟩ := residualGuard lev
  let test := fun a m => bif eval (oneSite a m) then none else some m
  have ct : Computable₂ test :=
    Computable.cond (he.comp oneSite_pr.to_comp) (Computable.const none)
      (Computable.option_some.comp Computable.snd)
  have ex (a : Input) (ga : guard a = true) : ∃ m c, test a m = some c := by
    have e := (guard_ok _).mp ga
    obtain ⟨m,_,inf⟩ := e.2
    have fail : eval (oneSite a m) ≠ true :=
      fun h => (oneSite_iff a m).mp ((ok (oneSite a m) e).mp h) inf
    exact ⟨m,m,by simp [test,Bool.eq_false_iff.mpr fail]⟩
  obtain ⟨m,hm,hit,_⟩ := typedHitOn hg 0 ct ex
  refine ⟨fun a => gradientCost (width a) (height a) (m a),
    toll_pr.to_comp.comp (Primrec.nat_add.comp width_pr height_pr).to_comp hm,?_⟩
  intro a ga
  obtain ⟨r,hr⟩ := hit a ((guard_ok _).mpr ga)
  apply gradient_of_pins (Nat.succ_pos _) (Nat.succ_pos _) (background_axial a)
    (background_stable a)
  intro possible
  cases h : eval (oneSite a r) with
  | true => simp [test,h] at hr
  | false =>
    have eq : r = m a := by simpa [test,h] using hr
    rw [eq] at h
    have := (ok (oneSite a (m a)) ga).mpr possible
    exact Bool.false_ne_true (h.symm.trans this)

def tryPins (eval : Probe → Bool) (D : Input → Nat) (z : Query) : Bool :=
  (tables (2*(D z.1 * sourceRadius z.2)) (sources z.2)).any (fun t => eval (z,t))

theorem tryPins_computable {eval : Probe → Bool} {D : Input → Nat}
    (he : Computable eval) (hd : Computable D) : Computable (tryPins eval D) := by
  have cost : Computable (fun z : Query => 2 * (D z.1 * sourceRadius z.2)) :=
    Primrec.nat_double.to_comp.comp (Primrec.nat_mul.to_comp.comp (hd.comp Computable.fst)
      (sourceRadius_pr.comp Primrec.snd).to_comp)
  exact list_any_computable
    (tables_pr.to_comp.comp cost (sources_pr.comp Primrec.snd).to_comp) he []

theorem tryPins_iff {eval : Probe → Bool} {D : Input → Nat}
    (ok : ∀ z, Eligible z → (eval z = true ↔ Possible z))
    (z : Query) (g : ResidualExplosive z.1) (hd : GradientBound (background z.1) (D z.1)) :
    tryPins eval D z = true ↔ ¬ InfiniteAt (deposit (background z.1) z.2) O := by
  rw [tryPins,List.any_eq_true,pinTables_iff hd,pinTables,← tables_exact]
  constructor
  · rintro ⟨t,mt,yes⟩
    exact ⟨lookup t,List.mem_map.mpr ⟨t,mt,rfl⟩,(ok (z,t) g).mp yes⟩
  · rintro ⟨a,ma,yes⟩
    obtain ⟨t,mt,rfl⟩ := List.mem_map.mp ma
    exact ⟨t,mt,(ok (z,t) g).mpr yes⟩

theorem PinDecision.pc (pins : PinDecision) (lev : LevineProblem) : PCProblem raw := by
  obtain ⟨D,hd,grad⟩ := pins.gradient lev
  obtain ⟨eval,he,ok⟩ := pins
  obtain ⟨guard,hg,guard_ok⟩ := residualGuard lev
  apply pc_screen_residual_iff.mpr
  refine ⟨fun z => bif guard z.1 then tryPins eval D z else true,
    Computable.cond (hg.comp Computable.fst) (tryPins_computable he hd)
      (Computable.const true),?_⟩
  intro z screen_none
  dsimp only
  cases h : guard z.1 with
  | true =>
    have good := (guard_ok _).mp h
    exact tryPins_iff ok z good (grad _ good)
  | false =>
    refine iff_of_true rfl ?_
    intro inf
    have ex := (explosive_iff_some_list _).mpr ⟨z.2,propagates inf⟩
    have := (guard_ok _).mpr ⟨screen_none,ex⟩
    exact Bool.false_ne_true (h.symm.trans this)

end Arena.Finite
