import Arena.PointPanel
import Arena.FinitePanel

/-! A finite independent choice of no mask or one recorded mask per panel. -/
namespace Arena.Pinned
open Arena.Slope Arena.Point Arena.Alt Arena.Finite

variable {α β γ : Type}

def catalog (L : List α) (W : List β) : List (List (α × β)) :=
  L.foldr (fun x c => c.flatMap (fun l => l :: W.map (fun t => (x,t)::l))) [[]]

theorem catalog_nil (W : List β) : catalog ([] : List α) W = [[]] := rfl

theorem catalog_cons (x : α) (L : List α) (W : List β) :
    catalog (x::L) W = (catalog L W).flatMap (fun l => l :: W.map (fun t => (x,t)::l)) := rfl

theorem catalog_mem {L : List α} {W : List β} {l : List (α × β)} {e : α} {t : β}
    (hl : l ∈ catalog L W) (he : (e,t) ∈ l) : e ∈ L ∧ t ∈ W := by
  induction L generalizing l with
  | nil =>
    simp only [catalog_nil,List.mem_singleton] at hl
    simp [hl] at he
  | cons x L ih =>
    rw [catalog_cons,List.mem_flatMap] at hl
    obtain ⟨k,hk,h⟩ := hl
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨List.mem_cons_of_mem _ (ih hk he).1,(ih hk he).2⟩
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp h
    rcases List.mem_cons.mp he with h | he
    · cases h
      exact ⟨List.mem_cons_self,hs⟩
    exact ⟨List.mem_cons_of_mem _ (ih hk he).1,(ih hk he).2⟩

theorem catalog_choose {L : List α} {W : List β} {P : α → Prop} {Q : α → β → Prop}
    (step : ∀ e ∈ L, P e → ∃ t ∈ W, Q e t) :
    ∃ l ∈ catalog L W, (∀ e ∈ L, P e → ∃ t, (e,t) ∈ l) ∧ ∀ z ∈ l, P z.1 ∧ Q z.1 z.2 := by
  classical
  induction L with
  | nil => exact ⟨[],by simp [catalog_nil]⟩
  | cons x L ih =>
    obtain ⟨l,hl,cov,ok⟩ := ih (fun e he => step e (List.mem_cons_of_mem _ he))
    rw [catalog_cons]
    by_cases px : P x
    · obtain ⟨t,ht,qt⟩ := step x List.mem_cons_self px
      refine ⟨(x,t)::l,List.mem_flatMap.mpr ⟨l,hl,List.mem_cons_of_mem _
        (List.mem_map.mpr ⟨t,ht,rfl⟩)⟩,?_,?_⟩
      · intro e he pe
        rcases List.mem_cons.mp he with rfl | he
        · exact ⟨t,List.mem_cons_self⟩
        obtain ⟨u,hu⟩ := cov _ he pe
        exact ⟨u,List.mem_cons_of_mem _ hu⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact ⟨px,qt⟩
        exact ok z hz
    · refine ⟨l,List.mem_flatMap.mpr ⟨l,hl,List.mem_cons_self⟩,?_,ok⟩
      intro e he pe
      rcases List.mem_cons.mp he with rfl | he
      · exact False.elim (px pe)
      exact cov _ he pe

theorem catalog_map (f : α → γ) (L : List α) (W : List β) :
    catalog (L.map f) W = (catalog L W).map (fun l => l.map (fun z => (f z.1,z.2))) := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    simp only [List.map_cons,catalog_cons,ih,List.flatMap_map,List.map_flatMap,
      List.map_map,Function.comp_def]

abbrev Selection := List (Panel × Table)
abbrev SelectionCode := List (PanelCode × Table)

def readSelection (p q : Nat) (cl : SelectionCode) : Selection :=
  cl.map (fun z => (readPanel p q z.1,z.2))

def plainList (l : Selection) : List Panel := (l.filter (fun z => !z.1.wall)).map Prod.fst

def walls (l : Selection) : Selection := l.filter (fun z => z.1.wall)

def totalBits (ns : List Site) (W D N : Nat) (bits : Region) (l : Selection) : Region :=
  fun x => bits x || (walls l).any (fun z => wallBit ns W D N z.1 z.2 x)

variable {b : Field} {H : Signed} {ns : List Site} {W D N p q : Nat} {bits : Region}
  {l : Selection} {e : Panel} {t : Table}

theorem totalBits_iff (ns : List Site) (W D N : Nat) (bits : Region) (l : Selection) (x : Site) :
    totalBits ns W D N bits l x = true ↔ bits x = true ∨
      ∃ z ∈ walls l, wallBit ns W D N z.1 z.2 x = true := by
  simp only [totalBits,Bool.or_eq_true,List.any_eq_true]

theorem totalBits_uniform (u : Uniform ns W W D bits) (lt : N < D)
    (inside : ∀ z ∈ walls l, z.1.X ∈ ns ∧ z.1.Y ∈ ns) :
    Uniform ns W W D (totalBits ns W D N bits l) := by
  intro x y he
  apply Bool.eq_iff_iff.mpr
  rw [totalBits_iff,totalBits_iff,u x y he]
  exact or_congr Iff.rfl (exists_congr fun z =>
    and_congr_right (fun hz => by
      have ⟨mx,my⟩ := inside z hz
      rw [wallBit_uniform z.1 z.2 lt mx my x y he]))

theorem totalBits_local
    (real : ∃ F, Local b F ∧ Alt.Trace.Exterior (fun x => F x = Alt.Trace.marked H bits x))
    (fit : ∀ z ∈ walls l, Fits H bits z.1 (wallBit ns W D N z.1 z.2))
    (peak : ∀ z ∈ walls l, FinitePeak b z.1.f z.1.X z.1.Y) :
    TailLocal b (Alt.Trace.marked H (totalBits ns W D N bits l)) := by
  unfold totalBits
  generalize walls l = v at *
  induction v with
  | nil =>
    obtain ⟨F,loc,eq⟩ := real
    simp only [List.any_nil,Bool.or_false]
    exact (TailLocal.of_local loc).congr eq
  | cons z v ih =>
    have h := (fit z List.mem_cons_self).local (peak z List.mem_cons_self) real
    have r := ih (fun a ha => fit _ (List.mem_cons_of_mem _ ha))
      (fun a ha => peak _ (List.mem_cons_of_mem _ ha))
    apply (h.join r).congr
    refine ⟨0,fun x _ => ?_⟩
    simp only [Alt.Trace.marked,List.any_cons]
    cases bits x <;> cases wallBit ns W D N z.1 z.2 x <;>
      cases v.any (fun w => wallBit ns W D N w.1 w.2 x) <;>
      simp only [Bool.or_true,Bool.or_false,Bool.toNat_true,
        Bool.toNat_false] <;> omega

#print axioms catalog_choose
#print axioms catalog_map
#print axioms totalBits_local
end Arena.Pinned
