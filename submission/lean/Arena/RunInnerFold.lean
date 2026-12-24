import Arena.RunInnerCore

/-! Traverse all binary tables and all panel choices without allocating
their full Cartesian product. The search stops as soon as a choice has
no witness in the supplied finite pool. -/
namespace Arena.Runtime
open Arena.Finite Arena.Pinned

def everyBitTable : List Site → (Table → Bool) → Bool
  | [], visit => visit []
  | x::xs, visit => everyBitTable xs fun t => visit ((x,0)::t) && visit ((x,1)::t)

theorem everyBitTable_iff (xs : List Site) (visit : Table → Bool) :
    everyBitTable xs visit = true ↔ ∀ t ∈ tables 1 xs, visit t = true := by
  induction xs generalizing visit with
  | nil => simp [everyBitTable,tables]
  | cons x xs ih =>
    rw [everyBitTable,ih]
    change _ ↔ ∀ u ∈ (tables 1 xs).flatMap (fun t =>
      ([0,1] : List Nat).map (fun n => (x,n)::t)), visit u = true
    simp only [List.forall_mem_flatMap,List.forall_mem_map,Bool.and_eq_true]
    simp

def everySelection (wall : Unit → List Site) : List PanelCode → (SelectionCode → Bool) → Bool
  | [], visit => visit []
  | e::es, visit => everySelection wall es fun l =>
      visit l && visit ((e,[])::l) && everyBitTable (wall ()) fun t => visit ((e,t)::l)

theorem everySelection_iff (wall : Unit → List Site) (es : List PanelCode)
    (visit : SelectionCode → Bool) :
    everySelection wall es visit = true ↔
      ∀ l ∈ catalog es ([] :: tables 1 (wall ())), visit l = true := by
  induction es generalizing visit with
  | nil => simp [everySelection,catalog_nil]
  | cons e es ih =>
    rw [everySelection,ih,catalog_cons]
    simp only [List.forall_mem_flatMap,List.forall_mem_cons,List.forall_mem_map,
      Bool.and_eq_true,everyBitTable_iff,and_assoc]

private theorem emptySelection (es : List PanelCode) (wall : List Table) :
    ([] : SelectionCode) ∈ catalog es wall := by
  induction es with
  | nil => exact List.mem_cons_self
  | cons e es ih =>
    rw [catalog_cons]
    exact List.mem_flatMap.mpr ⟨[],ih,List.mem_cons_self⟩

def innerStream (es : List PanelCode) (wall trace : Unit → List Site)
    (test : SelectionCode × Table → RejectCode → Bool) (ws : List RejectCode) : Bool :=
  if ws.isEmpty then false else
    everySelection wall es fun l =>
      everyBitTable (trace ()) fun t => ws.any (test (l,t))

theorem innerStream_eq (es : List PanelCode) (wall trace : Unit → List Site)
    (test : SelectionCode × Table → RejectCode → Bool) (ws : List RejectCode) :
    innerStream es wall trace test ws =
      coverTest (innerPairs es (tables 1 (wall ())) (tables 1 (trace ()))) test ws := by
  apply Bool.eq_iff_iff.mpr
  rw [coverTest_spec]
  simp only [innerPairs,List.forall_mem_flatMap,List.forall_mem_map]
  cases ws with
  | nil =>
    constructor
    · simp [innerStream]
    · intro h
      obtain ⟨_,m,_⟩ := h [] (emptySelection es _) _
        (Alt.Trace.bit_tables (fun _ => 0) (fun _ => Nat.zero_le _) (trace ()))
      exact False.elim (List.not_mem_nil m)
  | cons a ws =>
    simp only [innerStream,List.isEmpty_cons,Bool.false_eq_true,↓reduceIte,
      everySelection_iff,everyBitTable_iff,List.any_eq_true]

#print axioms innerStream_eq
end Arena.Runtime
