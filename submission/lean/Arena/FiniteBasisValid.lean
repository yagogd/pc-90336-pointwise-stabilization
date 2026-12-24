import Arena.FiniteBasisEffective

/-! No oracle is needed even to validate the input. The validity test
checks independence, complete coverage and equality of any duplicate
entries on the physical lattice. -/

namespace Arena.Torus.Skew

open Arena.Finite

variable {a c : Site} {u : Data} {b : Field}

def valid (u : Data) : Bool :=
  let d := (determinant u.1.1 u.1.2).natAbs
  decide (0 < d) &&
    ((residuesBox d d).all fun x => u.2.any fun t => same u.1.1 u.1.2 x t.1) &&
    (u.2.all fun t => decide (read u t.1 = t.2))

def validStable (u : Data) : Bool :=
  valid u && u.2.all fun t => decide (t.2 ≤ 3)

theorem same_rep (hd : determinant a c ≠ 0) (x y : Site) :
    let d := (determinant a c).natAbs
    same a c (repOf d d x) y = same a c x y := by
  intro d
  let f : Field := fun z => if same a c z y then 1 else 0
  have p : ∀ z i j, f (move a c z i j) = f z := by
    intro z i j
    simp only [f,same_move hd]
  have pos : 0 < d := by unfold d; omega
  have eq : f (repOf d d x) = f x := (basis_axial (a:=a) (c:=c) p).reduce pos pos x
  cases h : same a c (repOf d d x) y <;> cases g : same a c x y <;> simp [f,h,g] at *

theorem valid_iff : valid u = true ↔ Presents u (read u) := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.any_eq_true]
  constructor
  · rintro ⟨⟨pos,hit⟩,agree⟩
    have ind : determinant u.1.1 u.1.2 ≠ 0 := by omega
    refine ⟨ind,read_periodic ind,fun x => ?_,agree⟩
    obtain ⟨t,mt,yes⟩ := hit _ (repOf_mem pos pos x)
    exact ⟨t,mt,(same_iff ind).mp ((same_rep ind x t.1).symm.trans yes)⟩
  · intro h
    refine ⟨⟨by have := h.independent; omega,fun x _ => ?_⟩,h.agrees⟩
    obtain ⟨t,mt,rel⟩ := h.covers x
    exact ⟨t,mt,(same_iff h.independent).mpr rel⟩

theorem presents_iff : Presents u b ↔ valid u = true ∧ read u = b := by
  constructor
  · intro h
    exact ⟨valid_iff.mpr (h.read_eq.symm ▸ h),h.read_eq⟩
  · rintro ⟨ok,rfl⟩
    exact valid_iff.mp ok

theorem Presents.stable_iff (h : Presents u b) : Stable b ↔ ∀ t ∈ u.2, t.2 ≤ 3 := by
  constructor
  · intro st t mt
    rw [← h.agrees t mt]
    exact st _
  · intro small x
    obtain ⟨t,mt,⟨i,j,rfl⟩⟩ := h.covers x
    rw [h.periodic,h.agrees t mt]
    exact small t mt

theorem validStable_iff : validStable u = true ↔ Presents u (read u) ∧ Stable (read u) := by
  simp only [validStable,Bool.and_eq_true,valid_iff,List.all_eq_true,decide_eq_true_eq]
  exact and_congr_right (fun h => h.stable_iff.symm)

theorem table_for_periods (hd : determinant a c ≠ 0)
    (per : ∀ x i j, b (move a c x i j) = b x) : ∃ t, Presents ((a,c),t) b := by
  let d := (determinant a c).natAbs
  have pos : 0 < d := by unfold d; omega
  refine ⟨(residuesBox d d).map (fun x => (x,b x)),hd,per,fun x => ?_,?_⟩
  · let y := repOf d d x
    refine ⟨(y,b y),List.mem_map.mpr ⟨y,repOf_mem pos pos x,rfl⟩,?_⟩
    apply (same_iff hd).mp
    rw [← same_rep hd x y]
    exact (same_iff hd).mpr ⟨0,0,by simp [move,y,d]⟩
  · intro t mt
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp mt
    rfl

theorem coverage (b : Field) : RankTwo b ↔ ∃ u, Presents u b := by
  constructor
  · rintro ⟨a,c,hd,per⟩
    obtain ⟨t,h⟩ := table_for_periods (a:=a) (c:=c) (b:=b) hd per
    exact ⟨_,h⟩
  · rintro ⟨u,h⟩
    exact ⟨u.1.1,u.1.2,h.independent,h.periodic⟩

theorem valid_pr : Primrec valid := by
  have d : Primrec (fun u : Data => (determinant u.1.1 u.1.2).natAbs) :=
    abs_pr.comp (det_pr.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst))
  unfold valid
  refine Primrec.and.comp (Primrec.and.comp (Primrec.nat_lt.comp (Primrec.const 0) d).decide ?_) ?_
  · apply Primrec.list_all (residuesBox_pr.comp d d)
    apply Primrec.list_any (Primrec.snd.comp Primrec.fst)
    have root : Primrec (fun z : (Data × Site) × (Site × Nat) => z.1.1.1) :=
      Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
    exact same_pr (Primrec.fst.comp root) (Primrec.snd.comp root)
      (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)
  · apply Primrec.list_all Primrec.snd
    exact (Primrec.eq.comp (read_pr.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).decide

theorem validStable_pr : Primrec validStable := by
  unfold validStable
  refine Primrec.and.comp valid_pr ?_
  apply Primrec.list_all Primrec.snd
  exact (Primrec.nat_le.comp (Primrec.snd.comp Primrec.snd) (Primrec.const 3)).decide

#print axioms coverage
#print axioms presents_iff
#print axioms valid_pr
#print axioms validStable_pr

end Arena.Torus.Skew
