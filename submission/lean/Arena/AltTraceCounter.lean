import Arena.AltTraceObstacle

/-! Any violation of a proposed upper envelope has a bounded witness
with discrepancy one and exact, primitive-period traces on every
rational ray. -/
namespace Arena.Alt.Trace
open Arena.Point Arena.Slope

variable {b c a u : Field} {xs : List (Site × Nat)} {h f H G : Signed}
    {p q K : Nat} {m : Int} {X Y : Site}

def Tails (b : Field) (f h : Signed) : Prop :=
  ∀ X Y, Period b X → Cyl X f → determinant X Y ≠ 0 → projection Y X = 0 →
    ∃ G, Physical b G ∧ Cyl X G ∧ OnBands h G X Y

structure Breach (b : Field) (xs : List (Site × Nat)) (a : Field) (f H h : Signed) : Prop where
  phys : Physical b h
  pin : Finite.Capped (Finite.sources xs) a h
  one : ∀ x, h x ≤ H x + 1
  hit : ∃ x, H x < h x
  tails : Tails b f h

theorem Tails.plus (ht : Tails b f h) (m : Int) : Tails b f (fun x => h x + m) := by
  intro X Y per cy det orth
  obtain ⟨G,phys,cl,agr⟩ := ht X Y per cy det orth
  refine ⟨_,phys.plus m,cl.plus m,?_⟩
  intro B
  obtain ⟨T,eq⟩ := agr B
  exact ⟨T,fun x lo hi => congrArg (· + m) (eq x lo hi)⟩

theorem primitive_tails (phase : PhaseData b c p q f) (rec' : Recurrent c)
    (least : LeastMajorant c (obstacle xs a f m) u) (bd : ∀ x, u x ≤ K)
    (phys : Physical b (fun x => f x + m - u x)) :
    Tails b f (fun x => f x + m - u x) := by
  obtain ⟨B,_,sectors⟩ := sectors_least phase.hp phase.hq phase.per phase.stable rec'
    least bd obstacle_support
  have thin := sensor_thin c p q
  obtain ⟨P,D,pk,table⟩ := atlas_of_sectors phase.hp phase.hq phase.per least bd
    obstacle_support sectors thin
  have hh := obstacle_max phase least
  intro X Y per cy det orth
  have nx : X ≠ O := by intro e; apply det; simp [e,determinant,O]
  have pos : 0 < projection X (times P X) := by
    rw [show projection X (times P X) = _ from projection_sc X _ _]
    exact Int.mul_pos (by omega) (self_pos nx)
  have row : projection Y (times P X) = 0 := by
    rw [show projection Y (times P X) = _ from projection_sc Y _ _,orth,Int.mul_zero]
  have cap := cy.plus m
  have bg := period_multiple per P
  obtain ⟨G,a⟩ := atlas_along table cap
  have rig := hh.transfer a bg (cap.multiple P) pos
  have ends := sector_ends sectors thin cap pk nx orth a
  exact ⟨G,a.trace.physical bg phys,primitive per cap rig pk a.trace.period orth (det_swap det)
    ends,a.bands det row pos⟩

theorem capped_counterexample (phase : PhaseData b c p q f) (af : Affine p q O f)
    (rec' : Recurrent c) (low : Upper (fun x => -H x))
    (bad : ∃ h, Physical b h ∧ Finite.Capped (Finite.sources xs) a h ∧ ∃ x, H x < h x) :
    ∃ h, Breach b xs a f H h := by
  obtain ⟨v,hv,pv,x,lt⟩ := bad
  obtain ⟨m,u,_,least,bd,hh,phys,ge⟩ := dominate phase af hv pv
  let w (y : Site) := f y + m - u y
  have tails := primitive_tails phase rec' least bd phys
  obtain ⟨L,hl⟩ := phys.2
  obtain ⟨J,hj⟩ := low
  obtain ⟨z,_,top⟩ := intMax (fun _ : Site => True) (fun y => w y - H y)
    x trivial (L+J) (fun y _ => by
      have ha : w y ≤ L := hl y
      have hb : -H y ≤ J := hj y
      omega)
  let t := 1 - (w z-H z)
  have nt : t ≤ 0 := by
    have := top x trivial
    have g : v x ≤ w x := ge x
    unfold t
    omega
  refine ⟨_,phys.plus t,?_,?_,⟨z,?_⟩,tails.plus t⟩
  · intro y hy
    change w y + t ≤ _
    have a : w y ≤ a y := hh.pin y hy
    omega
  · intro y
    change w y + t ≤ _
    have := top y trivial
    unfold t; omega
  · change _ < w z + t
    unfold t; omega

#print axioms capped_counterexample
end Arena.Alt.Trace
