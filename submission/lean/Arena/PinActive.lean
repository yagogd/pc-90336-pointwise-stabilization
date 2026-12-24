import Arena.PointActive
import Arena.AltTraceRestricted

/-! All discrepancies of a capped competitor, together with the patches
forced by its active panels, form a change of the final proposed mask.
The mask need only agree with the change outside some finite disk. -/
namespace Arena.Pinned
open Arena.Point Arena.Slope Arena.Finite Arena.Alt

variable {b a : Field} {xs : Table} {H g h : Signed}
    {p q P Q D k N A r W : Nat} {cs : List Trace.RayCode}
    {V ms ns : List Site} {L : List Panel} {l : Selection} {bits : Region}
    {U : Patches} {x : Site} {w : Table}

theorem bit_at_max
    (eq : Trace.marked H bits x = max (Trace.marked H (Trace.base H (plainList l)) x) (h x)) :
    bits x = true ↔ Hit H h x ∨ Trace.base H (plainList l) x = true := by
  unfold Trace.marked at eq
  unfold Hit
  cases hb : bits x <;> cases ht : Trace.base H (plainList l) x <;>
    simp [hb,ht] at eq ⊢ <;> omega

theorem Active.eventual (act : Active b xs H h N ns W D L l U)
    (eq : Trace.Exterior (fun x =>
      Trace.marked H bits x = max (Trace.marked H (Trace.base H (plainList l)) x) (h x))) :
    Exterior.Eventual (asSet (totalBits ns W D N bits l))
      (fun x => Hit H h x ∨ ∃ z ∈ l, U z x) := by
  have pl := sync_outside (S:=l) (F:=fun z x =>
    z.1.wall = false → z.1.mark H x → Hit H h x ∨ U z x) (by
      intro z m
      cases hw : z.1.wall
      · exact ((act.plain _ m hw).2).imp (fun _ f _ => f)
      · exact ⟨0,fun _ _ bad => by simp at bad⟩)
  have wl := sync_outside (S:=walls l) (F:=fun z x =>
    wallBit ns W D N z.1 z.2 x = true ↔ U z x) (by
      intro z m
      obtain ⟨hz,hw⟩ := List.mem_filter.mp m
      exact (act.wall z hz hw).2.1.imp (fun _ v => v.1))
  apply (eq.both (pl.both wl)).imp
  rintro x ⟨ex,px,wx⟩
  rw [asSet,totalBits_iff,bit_at_max ex,marked_iff]
  constructor
  · rintro (yes|⟨z,m,hz⟩)
    · exact .inl (.inl yes)
    cases hw : z.1.wall
    · exact .inl (.inr ⟨z.1,(plain_iff _ _).mpr ⟨hw,z.2,m⟩,(act.plain _ m hw).1 x hz⟩)
    · have mw : z ∈ walls l := List.mem_filter.mpr ⟨m,hw⟩
      exact .inr ⟨z,mw,(wx z mw).mpr hz⟩
  · rintro ((hit|⟨e,he,hm⟩)|⟨z,mz,hz⟩)
    · exact .inl hit
    · obtain ⟨hw,t,mt⟩ := (plain_iff _ _).mp he
      exact (px (e,t) mt hw hm).imp_right (fun v => ⟨(e,t),mt,v⟩)
    · exact .inr ⟨z,(List.mem_filter.mp mz).1,(wx z mz).mp hz⟩

theorem Active.change (act : Active b xs H h N ns (wallPeriod P Q L) D L l U)
    (ch : Trace.Challenge b p q xs a H L cs g h)
    (setup : Setup b p q xs a V k H N cs A ns P Q D L ms r)
    (mem : l ∈ options ns P Q D L)
    (eq : Trace.Exterior (fun x => Trace.marked H (trial p q cs A ns P Q D H l w) x =
      max (Trace.marked H (Trace.base H (plainList l)) x) (h x))) :
    Exterior.Change (res b H) (Locked xs a H)
      (asSet (totalBits ns (wallPeriod P Q L) D N (trial p q cs A ns P Q D H l w) l))
      (Exceptions ms r) := by
  apply patched_change ch.phys ch.pin ch.one ch.hit act.patch _ (act.eventual eq)
  intro x hx
  by_cases sm : Exceptions ms r x
  · exact .inr sm
  left
  rcases hx with hit|⟨z,m,hz⟩
  · obtain ⟨v,mv,d⟩ := (setup.cover x).resolve_right sm
    obtain ⟨e,me,rfl⟩ := List.mem_map.mp mv
    obtain ⟨t,mt⟩ := act.selected e me ⟨x,hit,d⟩
    exact total_cone setup mem (e,t) mt w d
  · have me := option_mem mem m
    apply total_cone setup mem z m w
    apply into_depth setup me _ sm
    cases hw : z.1.wall
    · have hm := (act.plain z m hw).1 x hz
      exact (setup.check _ me).2.2.1 x (by unfold Panel.mark at hm; omega)
    · exact (act.wall z m hw).1 x hz

#print axioms Active.change
end Arena.Pinned
