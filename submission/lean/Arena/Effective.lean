import Arena.Target
import Arena.Cold

namespace Arena
open Primrec

theorem width_pr : Primrec width := Primrec.succ.comp Primrec.fst
theorem height_pr : Primrec height := Primrec.succ.comp (Primrec.fst.comp Primrec.snd)

theorem sample_pr {α : Type} [Primcodable α] {a : α → Input} {i j : α → Nat}
    (ha : Primrec a) (hi : Primrec i) (hj : Primrec j) :
    Primrec (fun z => background (a z) (i z,j z)) := by
  have xi := Primrec.nat_mod.comp hi (width_pr.comp ha)
  have yj := Primrec.nat_mod.comp hj (height_pr.comp ha)
  have col := (Primrec.list_getD ([] : List Nat)).comp
    (Primrec.snd.comp (Primrec.snd.comp ha)) xi
  have row := (Primrec.list_getD 0).comp col yj
  refine (Primrec.nat_mod.comp row (Primrec.const 4)).of_eq ?_
  intro z
  simp only [background,residue,← Int.natCast_emod,Int.toNat_natCast]

theorem cold_pr : Primrec hasColdLine := by
  unfold hasColdLine hasColdRow reflect
  apply Primrec.or.comp
  · apply Primrec.list_any (Primrec.list_range.comp height_pr)
    unfold Primrec₂
    apply Primrec.list_all (Primrec.list_range.comp (width_pr.comp Primrec.fst))
    unfold Primrec₂
    exact (Primrec.nat_le.comp
      (sample_pr (Primrec.fst.comp Primrec.fst) Primrec.snd (Primrec.snd.comp Primrec.fst))
      (Primrec.const 2)).decide
  · apply Primrec.list_any (Primrec.list_range.comp width_pr)
    unfold Primrec₂
    apply Primrec.list_all (Primrec.list_range.comp (height_pr.comp Primrec.fst))
    unfold Primrec₂
    exact (Primrec.nat_le.comp
      (sample_pr (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst) Primrec.snd)
      (Primrec.const 2)).decide

theorem high_pr : Primrec (fun a => allHigh (background a) (width a) (height a)) := by
  unfold allHigh
  apply Primrec.list_all (Primrec.list_range.comp height_pr)
  unfold Primrec₂
  apply Primrec.list_all (Primrec.list_range.comp (width_pr.comp Primrec.fst))
  unfold Primrec₂
  exact (Primrec.nat_le.comp (Primrec.const 2)
    (sample_pr (Primrec.fst.comp Primrec.fst) Primrec.snd (Primrec.snd.comp Primrec.fst))).decide

theorem classifyHigh_primrec : Primrec classifyHigh := by
  refine (Primrec.cond cold_pr (Primrec.const (some false))
    (Primrec.cond high_pr (Primrec.const (some true)) (Primrec.const none))).of_eq ?_
  intro a
  simp [classifyHigh,Bool.cond_eq_ite]

def Covered (a : Input) : Prop :=
  (ColdRow (background a) ∨ ColdCol (background a)) ∨ ∀ x, 2 ≤ background a x

/-- A Boolean function *on the stated subdomain only*. Outside it use classifyHigh
which returns none. No requirement or assumption on period sizes. -/
def highBit (a : Input) : Bool := (classifyHigh a).getD false

theorem highBit_pr : Primrec highBit :=
  Primrec.option_getD.comp classifyHigh_primrec (Primrec.const false)

theorem covered_correct (a : Input) (ha : Covered a) :
    highBit a = true ↔ WordExplosive (background a) := by
  have h := (classifyHigh_coverage a).mpr ha
  rw [wordExplosive_iff]
  unfold highBit
  cases he : classifyHigh a with
  | none => rw [he] at h; contradiction
  | some r => exact (classifyHigh_sound he).symm

theorem covered_decider : ∃ d : Input → Bool, Computable d ∧
    ∀ a, Covered a → (d a = true ↔ WordExplosive (background a)) :=
  ⟨highBit,highBit_pr.to_comp,covered_correct⟩

/-- The subdomain is proper. No cold line, and some values below two. -/
theorem coverage_gap : ∃ a : Input, ¬ Covered a := by
  refine ⟨(1,1,[[3,0],[0,3]]),?_⟩
  intro h
  have he := (classifyHigh_coverage _).mpr h
  exact (by decide : (classifyHigh (1,1,[[3,0],[0,3]])).isSome ≠ true) he

def completeUsing (g : Input → Bool) (a : Input) : Bool :=
  (classifyHigh a).getD (g a)

/-- Exact residual problem, including the requirement of a total algorithm. -/
theorem residual_iff :
    LevineProblem ↔ ∃ g : Input → Bool, Computable g ∧
      ∀ a, classifyHigh a = none → (g a = true ↔ WordExplosive (background a)) := by
  constructor
  · rintro ⟨d,h,c⟩
    exact ⟨d,h,fun a _ => c a⟩
  · rintro ⟨g,hg,hc⟩
    refine ⟨completeUsing g,Computable.option_getD classifyHigh_primrec.to_comp hg,?_⟩
    intro a
    unfold completeUsing
    cases he : classifyHigh a with
    | none => exact hc a he
    | some r => rw [wordExplosive_iff]; exact (classifyHigh_sound he).symm
end Arena
