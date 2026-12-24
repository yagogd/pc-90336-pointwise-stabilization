import Arena.FinitePins

/-! A one-site family of fixed-cap questions recovers a genuine uniform
gradient bound on any explosive background. Thus the algorithm need not
compute an additive constant in the growth estimate first. The same test
handles the assignments of an arbitrary physical list. -/

namespace Arena.Finite

open Slope

variable {b a : Field} {xs : List (Site × Nat)} {pins : List Site}
  {D p q : Nat} {h g : Signed} {x : Site}

def PinPossible (b : Field) (xs : List (Site × Nat)) (a : Field) : Prop :=
  ∃ g, Physical b g ∧ (∀ x ∈ sources xs, g x = a x) ∧ Good (deposit b xs) g

def ExactStabilizer (b : Field) (xs : List (Site × Nat)) (a v : Field) (C : Nat) : Prop :=
  Stabilizer (deposit b xs) v ∧ ∀ x ∈ sources xs, v x + a x = C

theorem pinPossible_iff :
    PinPossible b xs a ↔ ∃ v C, ExactStabilizer b xs a v C := by
  constructor
  · rintro ⟨g,hg,eq,legal⟩
    obtain ⟨v,C,hv,same⟩ := Physical.stabilizer (f:=g) (b:=deposit b xs) ⟨legal,hg.2⟩
    refine ⟨v,C.toNat,hv,?_⟩
    intro x hx
    have := same x
    rw [eq x hx] at this
    omega
  · rintro ⟨v,C,hv,eq⟩
    refine ⟨_,of_stabilizer (stab_mono (deposit_le b xs) hv) (C:Int),?_,
      (of_stabilizer hv (C:Int)).1⟩
    intro x hx
    have := eq x hx
    omega

theorem PinPossible.survives (yes : PinPossible b xs a) :
    ¬ InfiniteAt (deposit b xs) O := by
  obtain ⟨v,C,hv,_⟩ := pinPossible_iff.mp yes
  exact fun inf => no_explosion_iff.mpr ⟨v,hv⟩ (propagates inf)

theorem PinPossible.forces (yes : PinPossible b xs a)
    (ceiling : Capped (sources xs) a h)
    (major : ∀ g, Physical b g → Capped (sources xs) a g → ∀ x, g x ≤ h x) :
    SourcePass b xs a h := by
  obtain ⟨g,hg,eq,legal⟩ := yes
  have le := major g hg (fun x hx => Int.le_of_eq (eq x hx))
  intro x hx
  have same := Int.le_antisymm (ceiling x hx) ((eq x hx) ▸ le x)
  exact ⟨same,(legal x).lift (same.trans (eq x hx).symm) (fun y _ => le y)⟩

theorem SourcePass.possible (pass : SourcePass b xs a h) (loc : Local b h) :
    PinPossible b xs a := by
  obtain ⟨g,hg,eq⟩ := loc (sourceRadius xs + 1)
  refine ⟨g,hg,fun x hx => (eq x (Nat.le_succ_of_le (sources_bound hx))).trans
    (pass x hx).1,?_⟩
  intro x
  by_cases hx : x ∈ sources xs
  · have r := sources_bound hx
    exact (pass x hx).2.lift (eq x (by omega)) (fun y e =>
      Int.le_of_eq (eq y (by have := radius_adj e; omega)).symm)
  · unfold At; rw [away hx]; exact hg.1 x

theorem PinnedEnvelope.possible_iff (env : PinnedEnvelope b (sources xs) a h) :
    PinPossible b xs a ↔ SourcePass b xs a h :=
  ⟨fun yes => yes.forces env.ceiling env.major,fun pass => pass.possible env.localize⟩

theorem pinTables_iff (hd : GradientBound b D) (xs : List (Site × Nat)) :
    ¬ InfiniteAt (deposit b xs) O ↔ ∃ a ∈ pinTables xs D, PinPossible b xs a := by
  constructor
  · intro hn
    obtain ⟨a,ma,yes⟩ := pin_witness hd hn
    exact ⟨a,ma,yes⟩
  · rintro ⟨a,_,yes⟩
    exact yes.survives

theorem single_pin (b : Field) (m : Nat) :
    PinPossible b [(O,m)] (fun _ => 0) ↔ ¬ Explodes (add b O m) := by
  constructor
  · intro yes he
    exact yes.survives (he O)
  · intro hn
    obtain ⟨v,hv⟩ := no_explosion_iff.mp hn
    refine pinPossible_iff.mpr ⟨v,v O,hv,?_⟩
    intro x hx
    have e : x = O := by simpa [sources] using hx
    simp [e]

def gradientCost (p q m : Nat) := toll (p+q) m

private theorem toll_ge (r m : Nat) : 4^r*m ≤ toll r m := by
  induction r with
  | zero => simp [toll]
  | succ r ih =>
    rw [Nat.pow_succ,Nat.mul_comm _ 4,Nat.mul_assoc,toll]
    omega

theorem gradient_of_pins (hp : 0 < p) (hq : 0 < q)
    (per : Axial b p q) (hb : Stable b) {m : Nat}
    (fail : ¬ PinPossible b [(O,m)] (fun _ => 0)) :
    GradientBound b (gradientCost p q m) := by
  have he : Explodes (add b O m) :=
    Classical.byContradiction (fun h => fail ((single_pin b m).mpr h))
  have hd := gradient_of_mass hp hq per hb he
  intro s v hv y e
  have := hd s v hv y e
  have := toll_ge (p+q) m
  unfold gradientCost
  omega

end Arena.Finite
