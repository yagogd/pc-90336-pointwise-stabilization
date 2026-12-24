import Arena.TiltMax

/-! Integral coordinates on a band. The longitudinal period need not be primitive. -/
namespace Arena.Slope

def turn (a : Site) : Site := (a.2,-a.1)

theorem turn_dot (a : Site) : dot a (turn a) = 0 := by
  simp only [dot,turn]; grind

theorem norm_pos {a : Site} (ha : a ≠ O) : 0 < dot a a := by
  have sq (x : Int) : 0 ≤ x*x ∧ (x ≠ 0 → 0 < x*x) := by
    rcases Int.le_total 0 x with h|h
    · exact ⟨Int.mul_nonneg h h,fun hn => Int.mul_pos (by omega) (by omega)⟩
    · rw [← Int.neg_mul_neg x x]
      exact ⟨Int.mul_nonneg (by omega) (by omega),fun hn => Int.mul_pos (by omega) (by omega)⟩
  have := sq a.1
  have := sq a.2
  have : a.1 ≠ 0 ∨ a.2 ≠ 0 := by
    apply Classical.byContradiction
    intro hn
    apply ha; apply Prod.ext <;> simp only [O] <;> omega
  unfold dot; omega

theorem turn_ne {a : Site} (ha : a ≠ O) : turn a ≠ O := by
  intro e; have h := congrArg Prod.fst e; have h' := congrArg Prod.snd e
  simp only [turn,O] at h h'
  apply ha; apply Prod.ext <;> simp only [O] <;> omega

theorem dot_adj {x y : Site} (a : Site) (e : Adj x y) :
    (dot a y - dot a x).natAbs ≤ radius a := by
  rcases e with rfl|rfl|rfl|rfl <;>
    simp only [dot,E,W,N,S,radius,Int.mul_add,Int.mul_sub,Int.mul_one] <;> omega

theorem dot_bound (a x : Site) {r : Nat} (hr : radius x ≤ r) :
    (dot a x).natAbs ≤ radius a * r := by
  unfold radius at *
  apply Nat.le_trans (Int.natAbs_add_le ..)
  rw [Int.natAbs_mul,Int.natAbs_mul,Nat.add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ (by omega))

theorem transverse_bound {a : Site} (ha : a ≠ O) (x : Site) {u v : Nat}
    (hu : (dot a x).natAbs ≤ u) (hv : (dot (turn a) x).natAbs ≤ v) :
    radius x ≤ radius a * (u+v) := by
  have pos := Int.natAbs_pos.mpr (Int.ne_of_gt (norm_pos ha))
  have e : dot a a * x.1 = a.1 * dot a x + a.2 * dot (turn a) x := by
    simp only [dot,turn]; grind
  have g : dot a a * x.2 = a.2 * dot a x - a.1 * dot (turn a) x := by
    simp only [dot,turn]; grind
  have l := Nat.le_mul_of_pos_left x.1.natAbs pos
  have r := Nat.le_mul_of_pos_left x.2.natAbs pos
  rw [← Int.natAbs_mul,e] at l
  rw [← Int.natAbs_mul,g] at r
  replace l := Nat.le_trans l (Int.natAbs_add_le ..)
  replace r := Nat.le_trans r (Int.natAbs_sub_le ..)
  simp only [Int.natAbs_mul] at l r
  have := Nat.mul_le_mul_left a.1.natAbs hu
  have := Nat.mul_le_mul_left a.2.natAbs hu
  have := Nat.mul_le_mul_left a.1.natAbs hv
  have := Nat.mul_le_mul_left a.2.natAbs hv
  simp only [radius,Nat.add_mul,Nat.mul_add]
  omega

variable {a t : Site} {b : Field} {p q : Nat}

structure Strip (b : Field) (a t : Site) : Prop where
  ne : a ≠ O
  transverse : dot a t = 0
  advance : 0 < dot (turn a) t
  periodic : Period b t

theorem strip_exists (hp : 0 < p) (hq : 0 < q) (per : Axial b p q) (ha : a ≠ O) :
    ∃ t, Strip b a t := by
  let k := (p:Int)*q
  have kp : 0 < k := Int.mul_pos (by omega) (by omega)
  refine ⟨times k (turn a),ha,by rw [dot_times,turn_dot,Int.mul_zero],?_,?_⟩
  · rw [dot_times]
    exact Int.mul_pos kp (norm_pos (turn_ne ha))
  · have eq : times k (turn a) = ((a.2*q)*p,(-a.1*p)*q) := by
      apply Prod.ext <;> simp only [turn,times,k] <;> grind
    rw [eq]; exact per.period _ _

theorem period_multiple {b : Field} {t : Site} (h : Period b t) (k : Int) :
    Period b (times k t) := by
  have nat (n : Nat) : Period b (times n t) := by
    induction n with
    | zero => rw [Int.natCast_zero,times_zero]; exact period_zero _
    | succ n ih =>
      rw [Int.natCast_succ,times_add,times_one]
      exact ih.plus h
  by_cases hk : 0 ≤ k
  · simpa only [Int.toNat_of_nonneg hk] using nat k.toNat
  have eq : k = -(((-k).toNat:Int)) := by omega
  rw [eq]
  simpa only [times,Int.neg_mul] using (nat (-k).toNat).minus

def Cyl (t : Site) (h : Signed) : Prop := ∀ x, h (shift x t) = h x

theorem Cyl.multiple {h : Signed} (ht : Cyl t h) (k : Int) (x : Site) :
    h (shift x (times k t)) = h x := by
  have nat (n : Nat) (y : Site) : h (shift y (times n t)) = h y := by
    induction n with
    | zero => simp [shift_O]
    | succ n ih =>
      rw [Int.natCast_succ,times_add,times_one,← shift_assoc,ht,ih]
  by_cases hk : 0 ≤ k
  · simpa only [Int.toNat_of_nonneg hk] using nat k.toNat x
  have e := nat (-k).toNat (shift x (times k t))
  rw [shift_assoc,← times_add,show k + ((-k).toNat:Int) = 0 by omega,
    times_zero,shift_O] at e
  exact e.symm

def widthCost (a t : Site) (u : Nat) := radius a * (u+(dot (turn a) t).natAbs)

theorem Strip.cover (s : Strip b a t) {u : Nat} (x : Site) (h : (dot a x).natAbs ≤ u) :
    ∃ y k, radius y ≤ widthCost a t u ∧ x = shift y (times k t) := by
  let j := turn a
  let T := dot j t
  let k := dot j x / T
  have hT : 0 < T := s.advance
  let y := vec (times k t) x
  refine ⟨y,k,transverse_bound s.ne y ?_ ?_,(by rw [shift_comm]; exact (plus_vec ..).symm)⟩
  · simpa only [y,dot_vec,dot_times,s.transverse,Int.mul_zero,Int.sub_zero] using h
  · have e := Int.emod_add_mul_ediv (dot j x) T
    rw [Int.mul_comm T] at e
    have := Int.emod_nonneg (dot j x) (Int.ne_of_gt hT)
    have := Int.emod_lt_of_pos (dot j x) hT
    change (dot j (vec (times k t) x)).natAbs ≤ T.natAbs
    rw [dot_vec,dot_times]
    change dot j x % T + k*T = dot j x at e
    change (dot j x - k*T).natAbs ≤ T.natAbs
    omega

end Arena.Slope
