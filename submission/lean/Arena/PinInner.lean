import Arena.PinChamber

/-! Completeness of the inner test on the genuine envelope. A single
matching window suffices for all selections. The additional radius is
common to all paths, masks and local matching witnesses. -/
namespace Arena.Pinned
open Arena.Point Arena.Slope Arena.Finite Arena.Alt

variable {b a : Field} {xs : Table} {H g h : Signed}
    {p q P Q D k N A r W J K : Nat} {cs : List Trace.RayCode}
    {V ms ns : List Site} {L : List Panel} {l : Selection} {bits : Region}
    {t : ShapeCode}

theorem all_plain (align : Trace.AlignedData ns (lifted p q V) P Q D k H N L)
    (env : PinnedEnvelope b (sources xs) a H)
    (gen : ∀ e ∈ L, Genuine b p q xs V H e)
    (s : Setting b p q J g) (pl : HasPlane V)
    (code : Trace.Coded p q V cs) (near : NearHull p q V H K)
    (ph : Trace.Phases b p q J V H) (A : Nat) :
    ∃ B, ∀ l ∈ options ns P Q D L, ∀ w : Table,
      let bits := trial p q cs A ns P Q D H l w
      Trace.tryMatch b p q cs B ns (lifted p q V) P Q D A H
        (Trace.base H (plainList l)) bits = true →
      ∃ U, Local b U ∧ Trace.Exterior (fun x => U x = Trace.marked H bits x) := by
  let Ls := (options ns P Q D L).map plainList
  have sub (S) (hs : S ∈ Ls) : S ⊆ L := by
    obtain ⟨l,m,rfl⟩ := List.mem_map.mp hs
    exact plainList_subset m
  have join (S) (hs : S ∈ Ls) (e) (m : e ∈ S) : Trace.Joinable b p q V H e := by
    apply (gen _ (sub S hs m)).joinable env.localize s.hp s.hq s.per
    obtain ⟨l,_,rfl⟩ := List.mem_map.mp hs
    exact ((plain_iff _ _).mp m).1
  obtain ⟨B,hB⟩ := code.family s.per pl s.grad near ph align.1 align.2.1 align.shape
    (fun S m => (align.subset (sub S m)).uniform) env.localize join A
  exact ⟨B,fun _ m w => hB B (Nat.le_refl _) _ (List.mem_map.mpr ⟨_,m,rfl⟩) w⟩

theorem true_inner (s : Setting b p q J g) (pl : HasPlane V) (hk : 0 < k)
    (setup : Setup b p q xs a (lifted p q V) k (shapeRead (lifted p q V) k t)
      N cs A ns P Q D L ms r)
    (env : PinnedEnvelope b (sources xs) a (shapeRead (lifted p q V) k t))
    (gen : ∀ e ∈ L, Genuine b p q xs V (shapeRead (lifted p q V) k t) e)
    (scope : Scope (shapeRead (lifted p q V) k t) ns P Q D N L r)
    (code : Trace.Coded p q V cs) (near : NearHull p q V (shapeRead (lifted p q V) k t) K)
    (ph : Trace.Phases b p q J V (shapeRead (lifted p q V) k t)) :
    ∃ B, Inner b p q xs a (lifted p q V) k t N cs A ns P Q D L ms r B := by
  obtain ⟨B,ok⟩ := all_plain setup.align env gen s pl code near ph A
  refine ⟨B,?_⟩
  intro l mem w _ bits pass fit
  exact test_piece setup env gen scope mem s.hp s.hq hk s.per s.stable s.grad
    (ok l mem w pass) fit

#print axioms true_inner
end Arena.Pinned
