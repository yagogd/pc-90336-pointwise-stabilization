import Arena.TiltLimit
import Arena.TiltRise

/-! A two-dimensional strict support test over integer directions is
quantitative. A small support at i gives a nearly transverse direction.
Testing the exact transverse direction once more bounds both coordinates.
No compactness or passage from rational to real separating vectors. -/
namespace Arena.Slope

variable {b : Field} {p q D r : Nat} {s t x y v w a : Site}
  {F H d : Signed} {l : Template} {k c : Int}

theorem times_ne (hc : c ≠ 0) (hv : v ≠ O) : times c v ≠ O := by
  intro e
  have a := congrArg Prod.fst e
  have b := congrArg Prod.snd e
  simp only [times,O] at a b
  exact hv (Prod.ext ((Int.mul_eq_zero.mp a).resolve_left hc)
    ((Int.mul_eq_zero.mp b).resolve_left hc))

theorem dot_radius (a x : Site) : (dot a x).natAbs ≤ radius a * radius x :=
  dot_bound _ _ (Nat.le_refl _)

theorem dot_box {a x : Site} (ha : radius a ≤ r) (hx : radius x ≤ r) :
    (dot a x).natAbs ≤ r*r := Nat.le_trans (dot_radius ..) (Nat.mul_le_mul ha hx)

theorem product_count (a v x : Site) :
    dot (turn a) x * dot v (turn a) =
      dot a a * dot v x - dot a x * dot v a := by
  simp only [dot,turn]; grind

def gapSize (R C : Nat) := R*(C+(R*R*C+C*(R*R)))

theorem gap_bound {P : Site → Prop} {R C : Nat}
    (bounded : ∀ a, P a → radius a ≤ R)
    (strict : ∀ i, i ≠ O → ∃ a, P a ∧ 0 < dot a i)
    (small : ∀ a, P a → dot a x ≤ C) : radius x ≤ gapSize R C := by
  by_cases hx : x = O
  · simp [hx,O,radius]
  obtain ⟨a,ma,px⟩ := strict x hx
  have na : a ≠ O := by
    intro e; rw [e,dot_symm,dot_zero] at px; omega
  have ax : (dot a x).natAbs ≤ C := by have := small a ma; omega
  have ha := bounded a ma
  have tr : (dot (turn a) x).natAbs ≤ R*R*C+C*(R*R) := by
    let j := dot (turn a) x
    by_cases hj : j = 0
    · change j.natAbs ≤ _; omega
    obtain ⟨v,mv,pv⟩ := strict (times j (turn a)) (times_ne hj (turn_ne na))
    rw [dot_times] at pv
    have mul : j.natAbs ≤ (j*dot v (turn a)).natAbs := by
      rw [Int.natAbs_mul]
      exact Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr (fun z => by rw [z,Int.mul_zero] at pv; omega))
    have ev := dot_box (bounded v mv) ha
    have cross : (dot a x * dot v a).natAbs ≤ C*(R*R) := by
      rw [Int.natAbs_mul]; exact Nat.mul_le_mul ax ev
    have hn := dot_box ha ha
    have high : dot a a * dot v x ≤ (↑(R*R*C):Int) := by
      rw [Int.natCast_mul]
      have m1 := Int.mul_le_mul_of_nonneg_left (small v mv) (Int.le_of_lt (norm_pos na))
      have m2 := Int.mul_le_mul_of_nonneg_right (show dot a a ≤ (↑(R*R):Int) by omega)
        (show (0:Int) ≤ C by omega)
      exact Int.le_trans m1 m2
    have ident : j*dot v (turn a) = dot a a * dot v x - dot a x * dot v a :=
      product_count a v x
    change j.natAbs ≤ _
    omega
  exact Nat.le_trans (transverse_bound na x ax tr) (Nat.mul_le_mul_right _ ha)

def Inner (b : Field) (p q : Nat) (v : Site) (k : Int) : Prop :=
  ∀ i, i ≠ O → ∃ w, Linked b p q w ∧ dot v i < k*dot w i

theorem Inner.anchor (h : Inner b p q v k) : Anchor b p q v k := by
  intro i
  by_cases e : i = O
  · exact ⟨O,.start,by simp [e]⟩
  obtain ⟨a,ma,gt⟩ := h i e
  exact ⟨a,ma,Int.le_of_lt gt⟩

theorem gap_point (k : Int) (v w i : Site) :
    dot (vec v (times k w)) i = k*dot w i - dot v i := by
  rw [dot_symm (vec _ _),dot_vec,dot_times,dot_symm i w,dot_symm i v]

theorem Inner.margin (h : Inner b p q v k) (u : Setting b p q D d)
    (hk : 0 < k) (C : Nat) :
    ∃ B : Nat, ∀ i, B < radius i → dot v i + C ≤ k*d (lattice p q i) := by
  let R := radius v + k.natAbs*(D*(p+q)+D*(p+q))
  let P := fun a => ∃ w, Linked b p q w ∧ a = vec v (times k w)
  have bd (a : Site) (ha : P a) : radius a ≤ R := by
    obtain ⟨w,mw,rfl⟩ := ha
    obtain ⟨r,s⟩ := (mw.accessible u.stable).box u.grad
    apply Nat.le_trans (vec_rad _ _)
    apply Nat.add_le_add (Nat.le_refl _)
    rw [radius_times]; exact Nat.mul_le_mul_left _ (Nat.add_le_add r s)
  have strict (i : Site) (hi : i ≠ O) : ∃ a, P a ∧ 0 < dot a i := by
    obtain ⟨w,mw,gt⟩ := h i hi
    exact ⟨_,⟨w,mw,rfl⟩,by rw [gap_point]; omega⟩
  refine ⟨gapSize R C,fun i hi => ?_⟩
  apply Int.le_of_not_gt; intro bad
  apply Nat.not_le_of_gt hi
  apply gap_bound bd strict
  rintro a ⟨w,mw,rfl⟩
  rw [gap_point]
  have low := mw.under u i
  rw [Int.one_mul] at low
  have := Int.mul_le_mul_of_nonneg_left low (Int.le_of_lt hk)
  omega

end Arena.Slope
