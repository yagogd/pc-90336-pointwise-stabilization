import Arena.RunAtlas
import Arena.AltTraceAligned

/-! Uniformity on a proposed signature is checked by quantifying over
two independent physical sites in the Presburger decision procedure. -/
namespace Arena.Runtime
open Arena.Finite Arena.Pinned Arena.Alt
open Arena.Presburger (push)

def each {α : Type} (xs : List α) {P : α → Prop} (d : ∀ x, Decidable (P x)) :
    Decidable (∀ x ∈ xs, P x) := by
  let f := fun x => @decide (P x) (d x)
  exact decidable_of_iff (xs.all f = true) (by simp only [f,List.all_eq_true,decide_eq_true_eq])

def uniformOfRel {β : Type} (ns : List Site) (p q d : Nat) {h : Site → β}
    (eq : Rel (fun ρ => h (ρ 0,ρ 1) = h (ρ 2,ρ 3))) :
    Decidable (Uniform ns p q d h) := by
  have sm := Place.current.same Place.current.tail.tail ns p q d
  exact transfer (sm.imp eq).forallEnv
    ⟨fun a x y => a (push (push (push (push (fun _ => 0) y.2) y.1) x.2) x.1),
      fun u _ => u _ _⟩

def uniformHeight (ns : List Site) (p q d : Nat) {H : Signed} (hh : Height H) :
    Decidable (Uniform ns p q d H) :=
  uniformOfRel ns p q d (hh.eq hh.tail.tail)

def uniformBit (ns : List Site) (p q d : Nat) {A : Site → Prop}
    [DecidablePred A] (ha : Zone A) :
    Decidable (Uniform ns p q d (fun x => decide (A x))) :=
  uniformOfRel ns p q d ((ha.iff ha.tail.tail).congr (by
    intro ρ
    change (A (ρ 0,ρ 1) ↔ A (ρ 2,ρ 3)) ↔ _
    rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]))

def panelData (ns : List Site) (p q D : Nat) (H : Signed) (e : Panel) : Prop :=
  e.X ∈ ns ∧ e.Y ∈ ns ∧ e.i.natAbs < D ∧ e.j.natAbs < D ∧
  Uniform ns p q D (fun x => decide (H x ≤ e.f x + e.m)) ∧
  Uniform ns p q D (fun x => decide (H x = e.f x + e.m))

def panelDataDec (ns : List Site) (p q D : Nat) {H : Signed} (hh : Height H)
    (e : Panel) (he : Height e.f) : Decidable (panelData ns p q D H e) := by
  let add := he.add (Term.const e.m)
  letI := uniformBit ns p q D (A:=fun x => H x ≤ e.f x + e.m) (hh.le add)
  letI := uniformBit ns p q D (A:=fun x => H x = e.f x + e.m) (hh.eq add)
  unfold panelData
  infer_instance

end Arena.Runtime
