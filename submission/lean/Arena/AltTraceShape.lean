import Arena.AltTraceGlue
import Arena.FiniteShape

/-! Exact traces of finite tables added to a rounded support function.
A single, explicit forward sample recovers each value. -/
namespace Arena.Alt.Trace
open Arena.Point Arena.Slope Arena.Finite

def Null (V : List Site) (X : Site) : Prop := ∀ n ∈ V, projection n X ≤ 0

def sampleIndex (ns V : List Site) (D : Nat) (x : Site) : Nat :=
  D + (atlasSize ns + atlasSize V)*radius x + 1

def sample (ns V : List Site) (k D : Nat) (H : Signed) (X : Site) : Signed :=
  fun x => H (shift x (times (sampleIndex ns V D x) (times k X)))

variable {ns V : List Site} {p q k D L : Nat} {n X Y x : Site} {H F : Signed}

theorem size_mem (mem : n ∈ ns) (x : Site) :
    (projection n x).natAbs ≤ atlasSize ns * radius x :=
  Nat.le_trans (dot_radius n x) (Nat.mul_le_mul_right _ (atlasSize_le mem))

theorem magnitude (t : Site) (x : Site) (D : Nat) {i : Nat}
    (hi : D + (projection n x).natAbs < i) (pk : 0 < k) :
    (0 < projection n t → D ≤ projection n (shift x (times i (times k t)))) ∧
    (projection n t < 0 → projection n (shift x (times i (times k t))) ≤ -(D:Int)) := by
  change _ ∧ _
  have e : projection n (shift x (times i (times k t))) =
      projection n x + (i:Int) * ((k:Int)*projection n t) := by
    change dot n (shift x (times i (times k t))) = dot n x + (i:Int) * ((k:Int)*dot n t)
    rw [dot_shift,dot_times,dot_times]
  rw [e]
  have pos : 0 < (k:Int) := by omega
  constructor
  · intro s
    have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ (k:Int)*projection n t from Int.mul_pos pos s)
      (Int.natCast_nonneg i)
    omega
  · intro s
    have := Int.mul_le_mul_of_nonneg_left
      (show (k:Int)*projection n t ≤ -1 by have := Int.mul_neg_of_pos_of_neg pos s; omega) (Int.natCast_nonneg i)
    rw [Int.mul_neg,Int.mul_one] at this
    omega

theorem constant_row (zero : projection n X = 0) (k i : Nat) (x : Site) :
    projection n (shift x (times i (times k X))) = projection n x := by
  change dot n (shift x (times i (times k X))) = dot n x
  change dot n X = 0 at zero
  rw [dot_shift,dot_times,dot_times,zero,Int.mul_zero,Int.mul_zero,Int.add_zero]

theorem same_support {x y : Site}
    (eq : ∀ n ∈ V, projection n x = projection n y ∨
      (projection n x ≤ 0 ∧ projection n y ≤ 0)) :
    support V x = support V y := by
  induction V with
  | nil => rfl
  | cons n V ih =>
    change max (projection n x) (support V x) = max (projection n y) (support V y)
    rw [ih (fun z hz => eq z (.tail _ hz))]
    have := support_nonneg V y
    rcases eq n (.head _) with e|e <;> omega

theorem shape_agree (pk : 0 < k) (s : Uniform ns k k D (fun x => H x - plane V L x))
    (zero : Null V X) (x : Site) (i j : Nat)
    (hi : sampleIndex ns V D x ≤ i) (hj : sampleIndex ns V D x ≤ j) :
    H (shift x (times i (times k X))) = H (shift x (times j (times k X))) := by
  have large (n : Site) (le : (projection n x).natAbs ≤ (atlasSize ns+atlasSize V)*radius x) :
      D + (projection n x).natAbs < i ∧ D + (projection n x).natAbs < j := by
    unfold sampleIndex at *; omega
  have cmp (n : Site) (le : (projection n x).natAbs ≤ (atlasSize ns+atlasSize V)*radius x) :=
    And.intro (magnitude X x D (large n le).1 pk) (magnitude X x D (large n le).2 pk)
  have ex := s (shift x (times i (times k X))) (shift x (times j (times k X))) (by
    refine ⟨?_,?_,?_⟩
    · simp only [shift,times,residue_step]
    · simp only [shift,times,residue_step]
    · intro n hn
      have c := cmp n (Nat.le_trans (size_mem hn x)
        (Nat.mul_le_mul_right _ (Nat.le_add_right ..)))
      rcases Int.lt_trichotomy (projection n X) 0 with neg|eq|pos
      · have := c.1.2 neg
        have := c.2.2 neg
        unfold clip; omega
      · rw [constant_row eq,constant_row eq]
      · have := c.1.1 pos
        have := c.2.1 pos
        unfold clip; omega)
  have sup : support V (shift x (times i (times k X))) =
      support V (shift x (times j (times k X))) := by
    apply same_support
    intro n hn
    rcases Int.lt_or_eq_of_le (zero n hn) with neg|eq
    · have c := cmp n (Nat.le_trans (size_mem hn x)
        (Nat.mul_le_mul_right _ (Nat.le_add_left ..)))
      have := c.1.2 neg
      have := c.2.2 neg
      right; omega
    · left; rw [constant_row eq,constant_row eq]
  simp only [plane,sup] at ex
  omega

theorem sample_along (pk : 0 < k)
    (s : Uniform ns k k D (fun x => H x - plane V L x)) (zero : Null V X) :
    Along H (sample ns V k D H X) (times k X) :=
  fun x => ⟨_,fun i hi => shape_agree pk s zero x i _ hi (Nat.le_refl _)⟩

theorem sample_cyl (pk : 0 < k) (s : Uniform ns k k D (fun x => H x - plane V L x))
    (zero : Null V X) : Cyl (times k X) (sample ns V k D H X) :=
  (sample_along pk s zero).trace.period

theorem sample_bands (pk : 0 < k) (s : Uniform ns k k D (fun x => H x - plane V L x))
    (zero : Null V X) (det : determinant X Y ≠ 0) (orth : projection Y X = 0) :
    OnBands H (sample ns V k D H X) X Y := by
  apply (sample_along pk s zero).bands det
  · rw [show projection Y (times k X) = _ from projection_sc Y _ _,orth,Int.mul_zero]
  · rw [show projection X (times k X) = _ from projection_sc X _ _]
    exact Int.mul_pos (by omega) (self_pos (det_nz det))

end Arena.Alt.Trace
