import Arena.PinPanel
import Arena.FinitePatch
import Arena.FinitePresburgerLocal

/-! All panel coordinates except the height are literal. A signed
bias and a finite association list encode the affine height on one
rectangle, without normalizing its value at the origin. -/

namespace Arena.Finite

open Pinned Slope

abbrev PanelCode := (Site × Site) × (Site × Nat × Table) × (Int × Int × Int × Bool)
abbrev JumpWitness := Point.Quad × Bool × Int × Nat
abbrev PlainWitness := Nat × Nat × Nat
abbrev WallWitness := (Bool × Bool) × (Nat × Nat × Nat) × JumpWitness
abbrev PanelWitness := (Int × Int × Nat × Nat) × PlainWitness × WallWitness

def readPanel (p q : Nat) (e : PanelCode) : Panel :=
  ⟨e.1.1,e.1.2,e.2.1.1,phase p q e.2.1.1 (unbias e.2.1.2.1 (lookup e.2.1.2.2)),
    e.2.2.1,e.2.2.2.1,e.2.2.2.2.1,e.2.2.2.2.2⟩

theorem readPanel_affine {p q : Nat} (hp : 0 < p) (hq : 0 < q) (e : PanelCode) :
    Affine p q (readPanel p q e).v (readPanel p q e).f :=
  affine_phase hp hq _ _

theorem phase_table {p q : Nat} {v : Site} {f : Signed}
    (hp : 0 < p) (hq : 0 < q) (af : Affine p q v f) :
    ∃ (M : Nat) (t : Table), phase p q v (unbias M (lookup t)) = f := by
  obtain ⟨M,small⟩ := finite_signed_bound f (p+q)
  refine ⟨M,tabulate (bias M f) (residuesBox p q),?_⟩
  funext x
  have bound := small (repOf p q x) (by
    have := rep_radius hp hq x
    unfold Box
    unfold radius at this
    omega)
  rw [phase,unbias,lookup_tabulate _ _ _ (repOf_mem hp hq x)]
  unfold bias
  have := af.expand hp hq x
  omega

theorem readPanel_surjective {p q : Nat} {e : Panel}
    (hp : 0 < p) (hq : 0 < q) (af : Affine p q e.v e.f) :
    ∃ w, readPanel p q w = e := by
  obtain ⟨M,t,eq⟩ := phase_table hp hq af
  refine ⟨(e.pair,(e.v,M,t),(e.m,e.i,e.j,e.wall)),?_⟩
  simp only [readPanel,Panel.pair,eq]

variable {α β : Type} [Primcodable α] [Primcodable β]

structure PanelPR (e : α → Panel) : Prop where
  X : Primrec (fun z => (e z).X)
  Y : Primrec (fun z => (e z).Y)
  v : Primrec (fun z => (e z).v)
  f : Primrec₂ (fun z => (e z).f)
  m : Primrec (fun z => (e z).m)
  i : Primrec (fun z => (e z).i)
  j : Primrec (fun z => (e z).j)
  wall : Primrec (fun z => (e z).wall)

variable {e : α → Panel} {p q : α → Nat} {w : α → PanelCode}

theorem PanelPR.pull (he : PanelPR e) {g : β → α} (hg : Primrec g) :
    PanelPR (fun z => e (g z)) :=
  ⟨he.X.comp hg,he.Y.comp hg,he.v.comp hg,pullSigned he.f hg,
    he.m.comp hg,he.i.comp hg,he.j.comp hg,he.wall.comp hg⟩

theorem PanelPR.pair (he : PanelPR e) : Primrec (fun z => (e z).pair) := he.X.pair he.Y

theorem readPanel_pr (hp : Primrec p) (hq : Primrec q) (hw : Primrec w) :
    PanelPR (fun z => readPanel (p z) (q z) (w z)) := by
  have xy := Primrec.fst.comp hw
  have a := Primrec.fst.comp (Primrec.snd.comp hw)
  have d := Primrec.snd.comp (Primrec.snd.comp hw)
  have h := unbias_pr (Primrec.fst.comp (Primrec.snd.comp a))
    (pull lookup_pr (Primrec.snd.comp (Primrec.snd.comp a)))
  exact ⟨Primrec.fst.comp xy,Primrec.snd.comp xy,Primrec.fst.comp a,
    phase_pr hp hq (Primrec.fst.comp a) h,Primrec.fst.comp d,
    Primrec.fst.comp (Primrec.snd.comp d),Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp d)),
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp d))⟩

theorem readPanel_height (hp : Primrec p) (hq : Primrec q)
    (pp : ∀ z, 0 < p z) (pq : ∀ z, 0 < q z) (hw : Primrec w) :
    Presburger.Height (fun z => (readPanel (p z) (q z) (w z)).f) := by
  have a := Primrec.fst.comp (Primrec.snd.comp hw)
  have h := unbias_pr (Primrec.fst.comp (Primrec.snd.comp a))
    (pull lookup_pr (Primrec.snd.comp (Primrec.snd.comp a)))
  exact Presburger.Place.current.phase hp hq pp pq (Primrec.fst.comp a) h

end Arena.Finite
