import Arena.AltTraceSetup

/-! A capped violation can always be normalized to discrepancy one.
A genuine recurrent phase is needed only if a wall or a ray is used. -/
namespace Arena.Alt.Trace
open Arena.Point Arena.Slope Arena.Pinned Arena.Finite

structure Challenge (b : Field) (p q : Nat) (xs : Table) (a : Field)
    (H : Signed) (L : List Panel) (cs : List RayCode) (g h : Signed) : Prop where
  phys : Physical b h
  pin : Finite.Capped (Finite.sources xs) a h
  one : ∀ x, h x ≤ H x+1
  hit : ∃ x, H x < h x
  aff : Affine p q O g
  tail : (cs = [] ∧ ∀ e ∈ L, e.wall = false) ∨ Tails b g h

variable {b a : Field} {xs : Table} {H g h : Signed} {L : List Panel}
    {p q J P Q D k N A r : Nat} {ns V ms : List Site}
    {cs : List RayCode} {l : Selection}

theorem challenge (hp : 0 < p) (hq : 0 < q) (per : Axial b p q)
    (stable : Stable b) (grad : GradientBound b J)
    (setup : Setup b p q xs a V k H N cs A ns P Q D L ms r)
    (gate : Gate b p q cs L) (poss : PinPossible b xs a) :
    ∃ g h, Challenge b p q xs a H L cs g h := by
  have bad : ∃ h, Physical b h ∧ Finite.Capped (Finite.sources xs) a h ∧ ∃ x, H x < h x := by
    by_cases ex : ∃ h, Physical b h ∧ Finite.Capped (Finite.sources xs) a h ∧ ∃ x, H x < h x
    · exact ex
    exact False.elim (setup.fail (poss.forces setup.ceiling fun h hv pv x =>
      Int.not_lt.mp fun lt => ex ⟨h,hv,pv,x,lt⟩))
  rcases gate with bare | ⟨i,yes⟩
  · obtain ⟨v,hv,pv,x,lt⟩ := bad
    obtain ⟨M,hi⟩ := hv.2
    obtain ⟨z,_,top⟩ := intMax (fun _ : Site => True) (fun y => v y-H y)
      x trivial M (fun y _ => by have := hi y; have := setup.nonneg y; omega)
    let t := 1 - (v z-H z)
    have nt : t ≤ 0 := by have := top x trivial; unfold t; omega
    refine ⟨fun _ => 0,_,hv.plus t,?_,?_,⟨z,?_⟩,?_,.inl bare⟩
    · intro y hy
      change v y + t ≤ _
      have := pv y hy
      omega
    · intro y
      have := top y trivial
      unfold t
      omega
    · unfold t
      omega
    · intro x j
      simp [dot,O]
  · obtain ⟨g,c,af,phase,rec'⟩ := flatTest_sound hp hq per stable grad yes
    have low : Upper (fun x => -H x) := ⟨0,fun x => Int.neg_nonpos_of_nonneg (setup.nonneg x)⟩
    obtain ⟨h,ch⟩ := capped_counterexample phase af rec' low bad
    exact ⟨g,h,ch.phys,ch.pin,ch.one,ch.hit,af,.inr ch.tails⟩

theorem Challenge.enumerate (ch : Challenge b p q xs a H L cs g h)
    (per : Axial b p q) (stable : Stable b)
    (setup : Setup b p q xs a V k H N cs A ns P Q D L ms r)
    (mem : l ∈ options ns P Q D L)
    (lim : Restricted H (base H (plainList l)) h A (rays p q cs)) :
    ∃ t ∈ maskTables ns P Q D A (rays p q cs),
      let bits := trial p q cs A ns P Q D H l t
      Exterior (fun x => marked H bits x = max (marked H (base H (plainList l)) x) (h x)) ∧
        ∀ B, tryMatch b p q cs B ns V P Q D A H (base H (plainList l)) bits = true := by
  rcases ch.tail with ⟨rfl,_⟩ | tails
  · refine ⟨_,bit_tables (fun _ => 0) (fun _ => Nat.zero_le _) _,?_,fun _ => rfl⟩
    apply Exterior.imp lim
    intro x lt
    have le : h x ≤ marked H (base H (plainList l)) x := by
      apply Int.not_lt.mp
      intro hx
      obtain ⟨_,ha,_⟩ := lt hx
      exact List.not_mem_nil ha
    rw [Int.max_eq_left le]
    simp [trial,mask,rays,lanes,marked]
  · exact enumerate_checked setup.align.1 setup.align.2.1 setup.align.2.2.2.1
      (setup.align.subset (plainList_subset mem)).uniform setup.nonneg tails per stable ch.aff
      setup.rays ch.one lim

#print axioms challenge
#print axioms Challenge.enumerate
end Arena.Alt.Trace
