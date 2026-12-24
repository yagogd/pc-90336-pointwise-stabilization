import Arena.TiltEdges
import Arena.PointCross

/-! The classes of a numerator modulo its denominator give a useful
coloring of the lift. Two independent periodic monochromatic walks
force the coloring to be invariant under all base periods. -/
namespace Arena.Slope

def Color (F : Signed) (k : Int) (x y : Site) := F y % k = F x % k
def Mono (F : Signed) (k : Int) (x y : Site) := Point.Reach (Color F k x) x y
def Winding (p q : Nat) (F : Signed) (k : Int) (i : Site) :=
  ∃ x, Mono F k x (moveBy p q i x)

variable {p q : Nat} {s t x y z v w i j : Site} {F H : Signed} {l : Template} {k d : Int}

theorem Color.equiv (h : Color F k x y) : Color F k x = Color F k y := by
  funext u; unfold Color at *; rw [h]

theorem Mono.base (x : Site) : Mono F k x x := Point.Reach.base rfl
theorem Mono.color (a : Mono F k x y) : Color F k x y := Point.Reach.finish a

theorem Mono.trans (a : Mono F k x y) (c : Mono F k y z) : Mono F k x z :=
  Point.Reach.trans a (by rw [a.color.equiv]; exact c)

theorem Mono.symm (a : Mono F k x y) : Mono F k y x := by
  unfold Mono; rw [← a.color.equiv]; exact Point.Reach.symm a

theorem same_remainder {a b d k : Int} (e : a % k = b % k) :
    (a+d) % k = (b+d) % k := by
  rw [Int.add_emod,Int.add_emod b,e]

theorem Mono.move (a : Mono F k x y) (af : Affine p q v F) (i : Site) :
    Mono F k (moveBy p q i x) (moveBy p q i y) := by
  unfold Mono at *
  induction a with
  | base _ => exact .base rfl
  | step a e h ih =>
    refine .step ih (Point.adj_move e p q i) ?_
    unfold Color; rw [af,af]; exact same_remainder h

theorem Mono.repeat (a : Mono F k x (moveBy p q i x)) (af : Affine p q v F) (n : Nat) :
    Mono F k x (moveBy p q (times n i) x) := by
  induction n with
  | zero => simp only [Int.natCast_zero,times_zero,move_zero]; exact .base _
  | succ n ih =>
    rw [Int.natCast_succ,times_add,times_one,move_sum]
    exact a.trans (ih.move af i)

theorem move_refine (p q r : Nat) (x i : Site) :
    moveBy (p*r) (q*r) i x = moveBy p q (times r i) x := by
  simp only [moveBy,times,Int.natCast_mul]; grind

theorem Color.periodic (af : Affine p q v F) (hk : 0 < k) (x : Site) :
    Point.Periodic (Color F k x) (p*k.natAbs) (q*k.natAbs) := by
  intro y i
  rw [move_refine,Color,Color,af,dot_times,Int.natAbs_of_nonneg (Int.le_of_lt hk),
    Int.mul_comm k,Int.add_mul_emod_self_right]

theorem Mono.independent (a : Mono F k x (moveBy p q i x))
    (c : Mono F k y (moveBy p q j y)) (af : Affine p q v F)
    (hp : 0 < p) (hq : 0 < q) (hk : 0 < k) (ind : determinant i j ≠ 0) : Color F k x y := by
  have n : 0 < k.natAbs := by omega
  have m1 := a.repeat af k.natAbs
  have m2 := c.repeat af k.natAbs
  rw [← move_refine] at m1 m2
  apply Classical.byContradiction; intro bad
  exact ind (Point.crossing (Nat.mul_pos hp n) (Nat.mul_pos hq n)
    (Color.periodic af hk x) (fun _ hx hy => bad (Eq.trans (Eq.symm hy) hx)) m1 m2)

theorem of_independent (wi : Winding p q F k i) (wj : Winding p q F k j)
    (af : Affine p q v F) (hp : 0 < p) (hq : 0 < q) (hk : 0 < k)
    (ind : determinant i j ≠ 0) : ∃ w, v = times k w := by
  obtain ⟨x,a⟩ := wi
  obtain ⟨y,c⟩ := wj
  have h := a.independent c af hp hq hk ind
  have diff (u : Site) : dot v u = k*((F (moveBy p q u y))/k - (F y)/k) := by
    have r := c.move af u
    rw [← move_sum,shift_comm,move_sum] at r
    have a1 := a.independent r af hp hq hk ind
    have val := Int.emod_add_mul_ediv (F (moveBy p q u y)) k
    have val' := Int.emod_add_mul_ediv (F y) k
    have eq : F (moveBy p q u y) % k = F y % k := Eq.trans a1 (Eq.symm h)
    have use := af y u
    rw [Int.mul_sub]; omega
  exact ⟨(F (moveBy p q (1,0) y)/k-F y/k,F (moveBy p q (0,1) y)/k-F y/k),
    Prod.ext (by simpa [dot,times] using diff (1,0)) (by simpa [dot,times] using diff (0,1))⟩

theorem Winding.orthogonal (af : Affine p q v F) (hp : 0 < p) (hq : 0 < q) (hk : 0 < k)
    (bad : ¬∃ w, v = times k w) :
    ∃ w, w ≠ O ∧ ∀ i, Winding p q F k i → dot w i = 0 := by
  by_cases a : ∃ i, i ≠ O ∧ Winding p q F k i
  · obtain ⟨i,hi,wi⟩ := a
    refine ⟨normal i,?_,?_⟩
    · intro e; apply hi
      have := congrArg Prod.fst e
      have := congrArg Prod.snd e
      apply Prod.ext <;> simp only [normal,O] at * <;> omega
    · intro j wj
      rw [normal_dot]
      exact Classical.byContradiction (fun h => bad (of_independent wi wj af hp hq hk h))
  · refine ⟨(1,0),by decide,?_⟩
    intro i wi
    have eq : i = O := Classical.byContradiction (fun h => a ⟨i,h,wi⟩)
    rw [eq,dot_zero]

end Arena.Slope
