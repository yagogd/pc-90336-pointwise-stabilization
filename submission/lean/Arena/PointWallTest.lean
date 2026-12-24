import Arena.PointWallAtlas

/-! Exact finite checks for the three bounded-path obligations. -/
namespace Arena.Finite

open Arena.Pinned Arena.Slope Arena.Point Arena.Alt

def wallDepth (D : Nat) (i A L : Int) := D+i.natAbs+A.natAbs+L.natAbs+1

def drainTest (ns : List Site) (P Q D : Nat) (lower : Region) (X Y : Site) (M : Int)
    (n : Nat) : Bool :=
  let names := X::Y::ns
  let d := wallDepth D M M M
  atlasAll names P Q d (fun x => !lower x || decide (projection X x ≤ M)) &&
  routeAll names P Q d (fun x => lower x && decide (M < projection Y x)) lower
    (fun _ => false) (Point.neg Y) true n

def passageTest (ns : List Site) (P Q D : Nat) (upper : Region) (X Y : Site)
    (i A L : Int) (n : Nat) (up : Bool) : Bool :=
  routeAll (X::Y::ns) P Q (wallDepth D i A L)
    (fun x => upper x && decide (L ≤ projection Y x))
    (fun x => upper x && decide (A ≤ projection Y x))
    (fun x => decide (projection X x ≤ i)) Y up n

def spillTest (ns : List Site) (P Q D : Nat) (upper : Region) (X Y : Site)
    (i A L : Int) (n : Nat) : Bool := passageTest ns P Q D upper X Y i A L n true

def crossTest (ns : List Site) (P Q D : Nat) (upper : Region) (X Y : Site)
    (i A L : Int) (n : Nat) : Bool := passageTest ns P Q D upper X Y i A L n false

variable {H f : Signed} {m : Int} {upper : Region}
  {P Q D : Nat} {ns : List Site} {X Y x y : Site}

theorem wall_enlarge (u : Uniform ns P Q D upper) (X Y : Site) (i A L : Int) :
    Uniform (X::Y::ns) P Q (wallDepth D i A L) upper :=
  u.enlarge (by intro z hz; simp [hz]) (by unfold wallDepth; omega)

theorem drainTest_iff (hp : 0 < P) (hq : 0 < Q)
    (hu : Uniform ns P Q D (fun x => decide (H x < f x + m)))
    (X Y : Site) (M : Int) (n : Nat) :
    drainTest ns P Q D (fun x => decide (H x < f x+m)) X Y M n = true ↔
      DrainStep H f m X Y M n := by
  let e := fun x => decide (H x < f x+m)
  let d := wallDepth D M M M
  have large : M.natAbs < d := by unfold d wallDepth; omega
  have lo : Uniform (X::Y::ns) P Q d e := wall_enlarge hu X Y M M M
  have side : Uniform (X::Y::ns) P Q d (fun x => !e x || decide (projection X x ≤ M)) := by
    intro x y he
    dsimp only; rw [lo x y he]
    have := (uniform_clip he (show X ∈ X::Y::ns by simp) large).2
    simp [this]
  have begin' : Uniform (X::Y::ns) P Q d (fun x => e x && decide (M < projection Y x)) := by
    intro x y he
    dsimp only; rw [lo x y he]
    have := (uniform_clip he (show Y ∈ X::Y::ns by simp) large).2
    simp [show M < projection Y x ↔ M < projection Y y by omega]
  rw [drainTest,Bool.and_eq_true,atlasAll_iff hp hq side,
    routeAll_iff hp hq begin' lo (uniform_constant _ _ _ _ _)]
  simp only [e,DrainStep,Bool.or_eq_true,Bool.not_eq_true',Bool.and_eq_true,
    decide_eq_true_eq,decide_eq_false_iff_not,projection_neg,Int.neg_lt_neg_iff,
    Bool.false_eq_true,false_or,true_and]
  constructor
  · rintro ⟨a,b⟩ x hx
    refine ⟨(a x).resolve_left (fun h => h hx),?_⟩
    by_cases low : projection Y x ≤ M
    · exact .inl low
    · exact .inr (b x ⟨hx,by omega⟩)
  · intro test
    constructor
    · intro x
      by_cases hx : H x < f x + m
      · exact .inr (test x hx).1
      · exact .inl hx
    · rintro x ⟨hx,large⟩
      exact (test x hx).2.resolve_left (by omega)

theorem passageTest_iff (hp : 0 < P) (hq : 0 < Q)
    (hu : Uniform ns P Q D upper) (X Y : Site) (i A L : Int) (n : Nat) (up : Bool) :
    passageTest ns P Q D upper X Y i A L n up = true ↔
      ∀ x, upper x = true → L ≤ projection Y x →
        Finds (fun w => upper w = true ∧ A ≤ projection Y w)
          (fun u v => projection X v ≤ i ∨ up = true ∧ projection Y u < projection Y v) n x := by
  let d := wallDepth D i A L
  have top := wall_enlarge hu X Y i A L
  have test (c : Int) (small : c.natAbs < d) :
      Uniform (X::Y::ns) P Q d (fun x => upper x && decide (c ≤ projection Y x)) := by
    intro x y he
    dsimp only; rw [top x y he]
    have := (uniform_clip he (show Y ∈ X::Y::ns by simp) small).1
    simp [this]
  have side : Uniform (X::Y::ns) P Q d (fun x => decide (projection X x ≤ i)) := by
    intro x y he
    have := (uniform_clip he (show X ∈ X::Y::ns by simp)
      (show i.natAbs < d by unfold d wallDepth; omega)).2
    simp [this]
  rw [passageTest,routeAll_iff hp hq (test L (by unfold d wallDepth; omega))
    (test A (by unfold d wallDepth; omega)) side]
  simp only [Bool.and_eq_true,decide_eq_true_eq,and_imp]

theorem spillTest_iff (hp : 0 < P) (hq : 0 < Q)
    (hu : Uniform ns P Q D (fun x => decide (f x + m < H x)))
    (X Y : Site) (i A L : Int) (n : Nat) :
    spillTest ns P Q D (fun x => decide (f x+m < H x)) X Y i A L n = true ↔
      SpillStep H f m X Y i A L n := by
  rw [spillTest,passageTest_iff hp hq hu]
  simp only [SpillStep,decide_eq_true_eq,true_and]

theorem crossTest_iff (hp : 0 < P) (hq : 0 < Q)
    (hu : Uniform ns P Q D (fun x => decide (f x + m < H x)))
    (X Y : Site) (i A L : Int) (n : Nat) :
    crossTest ns P Q D (fun x => decide (f x+m < H x)) X Y i A L n = true ↔
      CrossStep H f m X Y i A L n := by
  rw [crossTest,passageTest_iff hp hq hu]
  simp only [CrossStep,decide_eq_true_eq,Bool.false_eq_true,false_and,or_false]

#print axioms drainTest_iff
#print axioms spillTest_iff
#print axioms crossTest_iff

end Arena.Finite
