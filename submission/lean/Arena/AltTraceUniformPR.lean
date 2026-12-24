import Arena.AltTraceAligned
import Arena.FinitePanel
import Arena.FiniteClock

/-! The exact uniformity of a height or bit on an arbitrary signature
is a Presburger assertion in two independent sites. No estimate for a
common refinement is used by this checker. -/
namespace Arena.Alt.Trace
open Arena.Point Arena.Slope Arena.Pinned Arena.Finite Arena.Presburger

variable {α β : Type} [Primcodable α] {ns V : α → List Site} {P Q D k : α → Nat}
    {H : α → Signed} {t : α → ShapeCode}

theorem uniform_rel_pr {h : α → Site → β} (hn : Primrec ns)
    (hp : Primrec P) (hq : Primrec Q) (hd : Primrec D)
    (eq : Rel (fun z ρ => h z (ρ 0,ρ 1) = h z (ρ 2,ρ 3))) :
    PrimrecPred (fun z => Uniform (ns z) (P z) (Q z) (D z) (h z)) := by
  have sm := Place.current.same Place.current.tail.tail hn hp hq hd
  refine (sm.imp eq).forallEnv.of_eq ?_
  intro z
  exact ⟨fun all x y => all (push (push (push (push (fun _ => 0) y.2) y.1) x.2) x.1),
    fun u _ => u _ _⟩

theorem uniform_height_pr (hn : Primrec ns) (hp : Primrec P) (hq : Primrec Q)
    (hd : Primrec D) (hh : Height H) :
    PrimrecPred (fun z => Uniform (ns z) (P z) (Q z) (D z) (H z)) :=
  uniform_rel_pr hn hp hq hd (hh.eq hh.tail.tail)

theorem uniform_bit_pr {A : α → Site → Prop} [∀ z x, Decidable (A z x)]
    (hn : Primrec ns) (hp : Primrec P) (hq : Primrec Q) (hd : Primrec D) (ha : Zone A) :
    PrimrecPred (fun z => Uniform (ns z) (P z) (Q z) (D z) (fun x => decide (A z x))) :=
  uniform_rel_pr hn hp hq hd ((ha.iff ha.tail.tail).congr (by
    intro z ρ
    change (A z (ρ 0,ρ 1) ↔ A z (ρ 2,ρ 3)) ↔ _
    rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]))

theorem shapeData_pr (hn : Primrec ns) (hv : Primrec V) (hp : Primrec P) (hq : Primrec Q)
    (hd : Primrec D) (hk : Primrec k) (ht : Primrec t) :
    PrimrecPred (fun z => ShapeData (ns z) (V z) (P z) (Q z) (D z) (k z)
      (shapeRead (V z) (k z) (t z))) := by
  unfold ShapeData
  exact uniform_height_pr hn hp hq hd
    ((Place.current.shapeRead hv hk ht).sub (Place.current.plane hv hk))

#print axioms shapeData_pr
end Arena.Alt.Trace
