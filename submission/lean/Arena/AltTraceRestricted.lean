import Arena.AltTraceChallenge
import Arena.PinScope

/-! Outside a finite disk a hit missed by every selected plain panel
must lie on a listed ray. The bound is the one in the certificate and
does not depend on the competing field. -/
namespace Arena.Alt.Trace
open Arena.Point Arena.Slope Arena.Pinned Arena.Finite

variable {b a : Field} {xs : Table} {H g h : Signed} {L : List Panel}
    {p q J P Q D k N A r : Nat} {ns V ms : List Site}
    {cs : List RayCode} {l : Selection}

theorem Challenge.restricted (ch : Challenge b p q xs a H L cs g h)
    (setup : Setup b p q xs a V k H N cs A ns P Q D L ms r)
    (cov : ∀ e ∈ L, e.fires H h N → ∃ t, (e,t) ∈ l)
    (high : ∀ z ∈ walls l, Exterior (fun x => Cone z.1.X z.1.Y N x → h x ≤ H x)) :
    Restricted H (base H (plainList l)) h A (rays p q cs) := by
  obtain ⟨M,hi⟩ := ch.phys.2
  obtain ⟨R,low⟩ := setup.low M
  obtain ⟨K,out⟩ := sync_outside (S:=walls l)
    (F:=fun z x => Cone z.1.X z.1.Y N x → h x ≤ H x) high
  refine ⟨R+K,fun x gx gt => ?_⟩
  have lt : H x < h x := by unfold marked at gt; omega
  rcases low x (by omega) (Int.le_trans (Int.le_of_lt lt) (hi x)) with ⟨s,m,c⟩ | lane
  · obtain ⟨e,he,rfl⟩ := List.mem_map.mp m
    obtain ⟨t,mt⟩ := cov e he ⟨x,lt,c⟩
    cases w : e.wall
    · have mem := (plain_iff e l).mpr ⟨w,t,mt⟩
      have bit := (marked_iff H l x).mpr ⟨e,mem,(setup.check e he).flat _ c⟩
      simp only [marked,bit,Bool.toNat_true,Int.natCast_one] at gt
      have := ch.one x
      omega
    · have le := out x (by omega) (e,t) (List.mem_filter.mpr ⟨mt,w⟩) c
      omega
  · exact lane

#print axioms Challenge.restricted
end Arena.Alt.Trace
