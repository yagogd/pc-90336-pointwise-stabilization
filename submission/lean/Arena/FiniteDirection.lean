import Arena.FinitePolar
import Arena.FiniteMember
import Arena.PointCommon

/-! Finite linear tests for directions. The existential tests use full
fronts. The universal tests at zero use all half-plane forts instead.
Four independent strict tests enforce a nonzero witness even without
assuming independence of the input normals. -/

namespace Arena.Finite

open Slope

variable {b : Field} {p q : Nat} {n u X Y : Site} {dx dy : Bool}

def positiveRow (n : Site) : Linear.Ineq :=
  Linear.lt (Linear.const 0) (dotForm n)

def weakRow (n : Site) : Linear.Ineq :=
  Linear.le (Linear.const 0) (dotForm n)

def forcedRow (n : Site) (dual : Bool) : Linear.Ineq :=
  bif dual then weakRow n else positiveRow n

def polarRows (ns : List Site) : Linear.System :=
  ns.map (fun n => Linear.le (dotForm n) (Linear.const 0))

def hasPositive (s : Linear.System) (n : Site) : Bool :=
  Linear.solve (positiveRow n :: s)

def excludes (s : Linear.System) (ns : List Site) : Bool :=
  ns.all (fun n => !(hasPositive s n))

def axes : List Site := [(1,0),(-1,0),(0,1),(0,-1)]

def directionTest (b : Field) (p q : Nat) (X Y : Site) (dx dy : Bool) : Bool :=
  axes.any (hasPositive (forcedRow X dy :: forcedRow Y dx :: polarRows (fullNormals b p q)))

def sideDirTest (b : Field) (p q : Nat) (Y : Site) : Bool :=
  hasPositive (polarRows (fullNormals b p q)) Y

def conePolarTest (b : Field) (p q : Nat) (X Y : Site) : Bool :=
  excludes [weakRow X,weakRow Y] (halfNormals b p q)

def sidePolarTest (b : Field) (p q : Nat) (Y : Site) : Bool :=
  excludes [weakRow Y] (halfNormals b p q)

private theorem row_value (n : Site) (d : Int) (z : Nat → Int) :
    Linear.val (dotForm n) d z = projection n (speed z) := by
  rw [dotForm_val,dot_symm]; rfl

theorem positiveRow_iff (n : Site) (d : Int) (z : Nat → Int) :
    Linear.Holds (positiveRow n) d z ↔ 0 < projection n (speed z) := by
  rw [positiveRow,Linear.holds_lt,row_value,Linear.val_const,Int.zero_mul]

theorem weakRow_iff (n : Site) (d : Int) (z : Nat → Int) :
    Linear.Holds (weakRow n) d z ↔ 0 ≤ projection n (speed z) := by
  rw [weakRow,Linear.holds_le,row_value,Linear.val_const,Int.zero_mul]

theorem forcedRow_iff (n : Site) (dual : Bool) (d : Int) (z : Nat → Int) :
    Linear.Holds (forcedRow n dual) d z ↔
      0 ≤ projection n (speed z) ∧ (dual = false → 0 < projection n (speed z)) := by
  cases dual <;> simp [forcedRow,weakRow_iff,positiveRow_iff]
  omega

theorem polarRows_spec (ns : List Site) :
    Encodes (polarRows ns) (fun _ u _ => ∀ n ∈ ns, projection n u ≤ 0) := by
  intro d z
  simp only [polarRows,List.forall_mem_map,Linear.holds_le,row_value,Linear.val_const,Int.zero_mul]

theorem hasPositive_iff {s : Linear.System} {A : Site → Prop}
    (spec : Encodes s (fun _ u _ => A u)) (n : Site) :
    hasPositive s n = true ↔ ∃ u, 0 < projection n u ∧ A u := by
  rw [hasPositive,Linear.solve_iff]
  unfold Encodes at spec
  simp only [Linear.Feasible,List.forall_mem_cons,positiveRow_iff,spec]
  constructor
  · rintro ⟨_,_,z,hz⟩
    exact ⟨speed z,hz⟩
  · rintro ⟨u,hu⟩
    exact ⟨1,by decide,pack 1 u 0 (fun _ => 0),hu⟩

theorem not_test (a : Bool) : (!a) = true ↔ ¬ a = true := by cases a <;> decide

theorem excludes_iff {s : Linear.System} {A : Site → Prop}
    (spec : Encodes s (fun _ u _ => A u)) (ns : List Site) :
    excludes s ns = true ↔ ∀ u, A u → ∀ n ∈ ns, projection n u ≤ 0 := by
  simp only [excludes,List.all_eq_true,not_test,hasPositive_iff spec]
  constructor
  · intro test u hu n hn
    exact Int.le_of_not_gt (fun h => test n hn ⟨u,h,hu⟩)
  · rintro h n hn ⟨u,hi,hu⟩
    exact Int.not_le_of_gt hi (h u hu n hn)

private theorem axes_detect (u : Site) : (∃ n ∈ axes, 0 < projection n u) ↔ u ≠ O := by
  obtain ⟨a,b⟩ := u
  simp [axes,projection,O]
  omega

theorem directionTest_iff (per : Axial b p q) (hb : Stable b) (hp : 0 < p) (hq : 0 < q)
    (X Y : Site) (dx dy : Bool) :
    directionTest b p q X Y dx dy = true ↔ ∃ u, Point.TestDir b X Y dx dy u := by
  let s := forcedRow X dy :: forcedRow Y dx :: polarRows (fullNormals b p q)
  let A (u : Site) := (0 ≤ projection X u ∧ (dy = false → 0 < projection X u)) ∧
    (0 ≤ projection Y u ∧ (dx = false → 0 < projection Y u)) ∧ Point.Polar b u
  have spec : Encodes s (fun _ u _ => A u) := by
    intro d z
    rw [List.forall_mem_cons,List.forall_mem_cons,forcedRow_iff,forcedRow_iff,
      polarRows_spec _ d z]
    simp only [A,polar_iff per hb hp hq]
  change axes.any (hasPositive s) = true ↔ _
  rw [List.any_eq_true]
  constructor
  · rintro ⟨n,hn,yes⟩
    obtain ⟨u,pos,⟨nx,sy⟩,⟨ny,sx⟩,pol⟩ := (hasPositive_iff spec n).mp yes
    exact ⟨u,(axes_detect u).mp ⟨n,hn,pos⟩,nx,ny,pol,sx,sy⟩
  · rintro ⟨u,h⟩
    obtain ⟨n,hn,pos⟩ := (axes_detect u).mpr h.ne
    exact ⟨n,hn,(hasPositive_iff spec n).mpr
      ⟨u,pos,⟨h.nx,h.simpleY⟩,⟨h.ny,h.simpleX⟩,h.polar⟩⟩

theorem sideDirTest_iff (per : Axial b p q) (hb : Stable b) (hp : 0 < p) (hq : 0 < q)
    (Y : Site) :
    sideDirTest b p q Y = true ↔ ∃ u, 0 < projection Y u ∧ Point.Polar b u := by
  rw [sideDirTest,hasPositive_iff (polarRows_spec _)]
  simp only [polar_iff per hb hp hq]

theorem conePolarTest_iff (per : Axial b p q) (hb : Stable b) (hp : 0 < p) (hq : 0 < q)
    (X Y : Site) : conePolarTest b p q X Y = true ↔ Point.ConePolar b X Y := by
  have spec : Encodes [weakRow X,weakRow Y]
      (fun _ u _ => 0 ≤ projection X u ∧ 0 ≤ projection Y u) := by
    intro d z
    simp [weakRow_iff]
  rw [conePolarTest,excludes_iff spec]
  simp only [Point.ConePolar,strongPolar_iff per hb hp hq,and_imp]

theorem sidePolarTest_iff (per : Axial b p q) (hb : Stable b) (hp : 0 < p) (hq : 0 < q)
    (Y : Site) : sidePolarTest b p q Y = true ↔ Point.SidePolar b Y := by
  have spec : Encodes [weakRow Y] (fun _ u _ => 0 ≤ projection Y u) := by
    intro d z
    simp [weakRow_iff]
  rw [sidePolarTest,excludes_iff spec]
  simp only [Point.SidePolar,strongPolar_iff per hb hp hq]

end Arena.Finite
