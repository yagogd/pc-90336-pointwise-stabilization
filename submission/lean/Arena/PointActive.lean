import Arena.PinScope
import Arena.AltTraceChallenge

/-! Selection of the activated sectors for one capped counterexample.
Only their finite tables enter the catalogue. The actual patches are
retained as proof witnesses, with equality of the patterns at infinity. -/
namespace Arena.Pinned
open Arena.Point Arena.Slope Arena.Finite Arena.Alt

abbrev Patches := Panel × Table → Site → Prop

structure Active (b : Field) (xs : Table) (H h : Signed) (N : Nat) (ns : List Site)
    (W D : Nat) (L : List Panel) (l : Selection) (U : Patches) : Prop where
  selected : ∀ e ∈ L, e.fires H h N → ∃ t, (e,t) ∈ l
  patch : ∀ z ∈ l, Patch b xs H h (U z)
  plain : ∀ z ∈ l, z.1.wall = false →
    (∀ x, U z x → z.1.mark H x) ∧ Trace.Exterior (fun x => z.1.mark H x → Hit H h x ∨ U z x)
  wall : ∀ z ∈ l, z.1.wall = true →
    (∀ x, U z x → InSector z.1 x) ∧
    Trace.Exterior (fun x => (wallBit ns W D N z.1 z.2 x = true ↔ U z x) ∧
      (Cone z.1.X z.1.Y N x → h x ≤ H x)) ∧
    ∀ bits, Trace.Exterior (fun x => max (H x) (h x) ≤ Trace.marked H bits x) →
      Fits H bits z.1 (wallBit ns W D N z.1 z.2)

variable {b a : Field} {xs : Table} {H g h : Signed} {L : List Panel}
    {p q J P Q D k N A r W : Nat} {ns V ms : List Site}
    {cs : List Trace.RayCode} {l : Selection} {U : Patches}

theorem select_active (ch : Trace.Challenge b p q xs a H L cs g h)
    (per : Axial b p q) (stable : Stable b) (grad : GradientBound b J)
    (setup : Setup b p q xs a V k H N cs A ns P Q D L ms r) :
    ∃ l ∈ options ns P Q D L, ∃ U, Active b xs H h N ns (wallPeriod P Q L) D L l U := by
  classical
  let W := wallPeriod P Q L
  let ok (e : Panel) (t : Table) (F : Site → Prop) :=
    Patch b xs H h F ∧
    (e.wall = false → (∀ x, F x → e.mark H x) ∧
      Trace.Exterior (fun x => e.mark H x → Hit H h x ∨ F x)) ∧
    (e.wall = true → (∀ x, F x → InSector e x) ∧
      Trace.Exterior (fun x => (wallBit ns W D N e t x = true ↔ F x) ∧
        (Cone e.X e.Y N x → h x ≤ H x)) ∧
      ∀ bits, Trace.Exterior (fun x => max (H x) (h x) ≤ Trace.marked H bits x) →
        Fits H bits e (wallBit ns W D N e t))
  have step (e) (m : e ∈ L) (fires : e.fires H h N) :
      ∃ t ∈ ([] :: wallTables ns W D), ∃ F, ok e t F := by
    have check := setup.check e m
    cases hw : e.wall
    · obtain ⟨F,u,v,q⟩ := (check.plain hw).2 h setup.good ch.phys ch.one fires
      exact ⟨[],List.mem_cons_self,F,u,fun _ => ⟨v,q⟩,fun a => by simp [hw] at a⟩
    have tails := ch.tail.resolve_left (fun f => by have := f.2 e m; simp [hw] at this)
    obtain ⟨mx,my,si,sj,hu,he⟩ := setup.align.2.2.2.2 e m
    have pos := wallPeriod_pos setup.align.1 setup.align.2.1 L
    obtain ⟨F,t,u,mt,v,q⟩ := check.tangent hw per stable grad ch.aff setup.align.1 setup.align.2.1
      hu he mx my si sj setup.align.2.2.1 (wallPeriod_dvd m (det_nz check.1) P Q)
      pos setup.good ch.phys ch.one tails fires
    exact ⟨t,List.mem_cons_of_mem _ mt,F,u,fun a => by simp [hw] at a,fun _ => ⟨v,q⟩⟩
  obtain ⟨l,mem,sel,all⟩ := catalog_choose (P:=fun e => e.fires H h N)
    (Q:=fun e t => ∃ F, ok e t F) step
  let U (z : Panel × Table) := if m : z ∈ l then Classical.choose (all _ m).2 else fun _ => False
  have spec (z) (m : z ∈ l) : ok z.1 z.2 (U z) := by
    rw [show U z = _ from dite_eq_left m]
    exact Classical.choose_spec (all _ m).2
  exact ⟨l,mem,U,sel,fun z m => (spec z m).1,fun z m => (spec z m).2.1,
    fun z m => (spec z m).2.2⟩

#print axioms select_active
end Arena.Pinned
