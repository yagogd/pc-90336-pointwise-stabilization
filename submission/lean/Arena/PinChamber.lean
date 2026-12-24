import Arena.PinScope

/-! Any admissible combined mask of the true atlas has full recurrent
sectors up to a finite union of strips and a single common disk. -/
namespace Arena.Pinned
open Arena.Point Arena.Slope Arena.Finite Arena.Alt

variable {b a : Field} {xs : Table} {H g h : Signed}
    {p q P Q D k N A r W J : Nat} {cs : List Trace.RayCode}
    {V ms ns F : List Site} {L : List Panel} {l : Selection} {bits : Region}
    {e : Panel} {z : Panel × Table} {x : Site} {w : Table}

theorem mask_chambers (setup : Setup b p q xs a V k H N cs A ns P Q D L ms r)
    (gen : ∀ e ∈ L, Genuine b p q xs F H e)
    (scope : Scope H ns P Q D N L r) (mem : l ∈ options ns P Q D L)
    (fit : ∀ z ∈ walls l, Fits H (trial p q cs A ns P Q D H l w) z.1
      (wallBit ns (wallPeriod P Q L) D N z.1 z.2)) :
    Exterior.Chambers (res b H) (Locked xs a H)
      (asSet (totalBits ns (wallPeriod P Q L) D N (trial p q cs A ns P Q D H l w) l)) ms r := by
  let S := l.map (fun z => z.1.pair)
  refine ⟨S,?_,?_⟩
  · intro a' ma
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp ma
    have mz' := option_mem mem mz
    obtain ⟨mx,my,_⟩ := setup.basis _ mz'
    exact ⟨mx,my,(gen _ mz').chamber (fun x hx => total_cone setup mem z mz w hx) a⟩
  intro x hx
  by_cases sm : Exceptions ms r x
  · exact .inl sm
  have inside (z : Panel × Table) (hz : z ∈ l) (h : InSector z.1 x) :
      ∃ s ∈ S, 0 ≤ projection s.1 x ∧ 0 ≤ projection s.2 x := by
    obtain ⟨a,b⟩ := into_depth setup (option_mem mem hz) h sm
    exact ⟨z.1.pair,List.mem_map.mpr ⟨z,hz,rfl⟩,
      Int.le_trans (Int.natCast_nonneg _) a,Int.le_trans (Int.natCast_nonneg _) b⟩
  right
  rcases (totalBits_iff ..).mp hx with bits|⟨z,hz,mark⟩
  · rw [trial_base setup sm,marked_iff] at bits
    obtain ⟨e,he,h⟩ := bits
    obtain ⟨_,t,m⟩ := (plain_iff _ _).mp he
    have ctl := (setup.check e (plainList_subset mem he)).2.2.1
    exact inside (e,t) m (ctl _ (by unfold Panel.mark at h; omega))
  · have far : r < radius x := Nat.lt_of_not_ge (fun e => sm (.inl e))
    exact inside z (List.mem_filter.mp hz).1 (scope x far l mem z hz ⟨_,fit _ hz⟩ mark)

theorem marked_raise (H : Signed) (bits : Region) :
    Trace.marked H bits = raise H (asSet bits) := by
  funext x
  unfold Trace.marked raise flag asSet
  cases bits x <;> simp

theorem test_piece {t : ShapeCode}
    (setup : Setup b p q xs a V k (shapeRead V k t) N cs A ns P Q D L ms r)
    (env : PinnedEnvelope b (sources xs) a (shapeRead V k t))
    (gen : ∀ e ∈ L, Genuine b p q xs F (shapeRead V k t) e)
    (scope : Scope (shapeRead V k t) ns P Q D N L r) (mem : l ∈ options ns P Q D L)
    (hp : 0 < p) (hq : 0 < q) (hk : 0 < k) (per : Axial b p q)
    (stable : Stable b) (grad : GradientBound b J)
    (real : ∃ U, Local b U ∧ Trace.Exterior (fun x => U x =
      Trace.marked (shapeRead V k t) (trial p q cs A ns P Q D (shapeRead V k t) l w) x))
    (fit : ∀ z ∈ walls l, Fits (shapeRead V k t) (trial p q cs A ns P Q D (shapeRead V k t) l w) z.1
      (wallBit ns (wallPeriod P Q L) D N z.1 z.2)) :
    let rs := Trace.rays p q cs
    let W := wallPeriod P Q L
    let U := W * Trace.period P Q rs
    let bits := trial p q cs A ns P Q D (shapeRead V k t) l w
    ∃ code, finalTest b p q xs a V k t (Trace.names ns rs) U U (Trace.depth D A)
      (totalBits ns W D N bits l) ms r code = true := by
  have loc := totalBits_local real fit (fun z hz =>
    (gen _ (option_mem mem (List.mem_filter.mp hz).1)).peak env hp hq per stable grad
      (List.mem_filter.mp hz).2)
  rw [marked_raise] at loc
  exact finalTest_complete hp hq hk per (inner_pos setup) (inner_pos setup)
    (inner_uniform setup mem w) setup.pins loc.valid (mask_chambers setup gen scope mem fit)
    (loc.no_change env)

#print axioms mask_chambers
#print axioms test_piece
end Arena.Pinned
