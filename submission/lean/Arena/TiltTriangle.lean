import Arena.TiltInterior

/-! Barycentric certificates of strict support, expressed with integer
weights and with zero as one of the three vertices. -/
namespace Arena.Slope

variable {b : Field} {p q D r : Nat} {s t x y v w a z i : Site}
  {F H d : Signed} {l : Template} {k c A B : Int}

theorem dot_independent (det : determinant x z ≠ 0) (h : dot x i = 0)
    (g : dot z i = 0) : i = O := by
  have e : determinant x z * i.1 = z.2 * dot x i - x.2 * dot z i := by
    simp only [determinant,dot]; grind
  have f : determinant x z * i.2 = x.1 * dot z i - z.1 * dot x i := by
    simp only [determinant,dot]; grind
  rw [h,g,Int.mul_zero,Int.mul_zero,Int.sub_self] at e f
  exact Prod.ext ((Int.mul_eq_zero.mp e).resolve_left det) ((Int.mul_eq_zero.mp f).resolve_left det)

theorem triangle_lt {a b k x y m : Int} (ha : 0 < a) (hb : 0 < b) (le : a+b < k)
    (pm : 0 ≤ m) (xm : x ≤ m) (ym : y ≤ m) (ne : x ≠ 0 ∨ y ≠ 0) :
    a*x+b*y < k*m := by
  by_cases z : m = 0
  · subst m
    have low := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt ha) xm
    have up := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hb) ym
    rcases ne with h|h
    · have := Int.mul_neg_of_pos_of_neg ha (show x < 0 by omega); omega
    · have := Int.mul_neg_of_pos_of_neg hb (show y < 0 by omega); omega
  · have step := Int.mul_lt_mul_of_pos_right le (show 0 < m by omega)
    rw [Int.add_mul] at step
    have := Int.mul_le_mul_of_nonneg_left xm (Int.le_of_lt ha)
    have := Int.mul_le_mul_of_nonneg_left ym (Int.le_of_lt hb)
    omega

theorem Inner.triangle (lx : Linked b p q x) (lz : Linked b p q z)
    (det : determinant x z ≠ 0) (ha : 0 < A) (hb : 0 < B) (le : A+B < k)
    (eq : v = shift (times A x) (times B z)) : Inner b p q v k := by
  intro i hi
  have ex : ∃ w, Linked b p q w ∧ 0 ≤ dot w i ∧ dot x i ≤ dot w i ∧ dot z i ≤ dot w i := by
    by_cases h : dot x i ≤ dot z i
    · by_cases s : 0 ≤ dot z i
      · exact ⟨z,lz,s,h,Int.le_refl _⟩
      · exact ⟨O,.start,by rw [dot_symm O,dot_zero]; omega⟩
    · by_cases s : 0 ≤ dot x i
      · exact ⟨x,lx,s,Int.le_refl _,by omega⟩
      · exact ⟨O,.start,by rw [dot_symm O,dot_zero]; omega⟩
  obtain ⟨w,lw,pm,xm,ym⟩ := ex
  have ne : dot x i ≠ 0 ∨ dot z i ≠ 0 := by
    by_cases h : dot x i = 0
    · exact .inr (fun e => hi (dot_independent det h e))
    · exact .inl h
  refine ⟨w,lw,?_⟩
  rw [eq,dot_symm (shift _ _) i,dot_shift,dot_times,dot_times,dot_symm i x,dot_symm i z]
  exact triangle_lt ha hb le pm xm ym ne

theorem det_resolve (x z w : Site) :
    times (determinant x z) w =
      shift (times (determinant w z) x) (times (determinant x w) z) := by
  apply Prod.ext <;> simp only [determinant,times,shift] <;> grind

theorem det_linear (x z w : Site) (a c : Int) :
    determinant x (shift (times a z) (times c w)) = a*determinant x z + c*determinant x w := by
  rw [← normal_dot,dot_shift,dot_times,dot_times,normal_dot,normal_dot]

theorem det_scalar {x v : Site} (e : Site) (h : determinant x v = 0) :
    times (dot e x) v = times (dot e v) x := by
  have a := congrArg (fun z => e.1*z) h
  have c := congrArg (fun z => e.2*z) h
  apply Prod.ext <;> simp only [times,dot,determinant] at a c ⊢ <;> grind

theorem off_axis {x z w : Site} (h : 0 < determinant x z * determinant x w) :
    ∃ c a b : Int, 0 < c ∧ 0 < b ∧ times c w = shift (times a x) (times b z) := by
  have det : determinant x z ≠ 0 := fun e => by rw [e,Int.zero_mul] at h; omega
  refine ⟨determinant x z * determinant x z,determinant x z * determinant w z,
    determinant x z * determinant x w,?_,h,?_⟩
  · by_cases pos : 0 < determinant x z
    · exact Int.mul_pos pos pos
    · have f : determinant x z < 0 := by omega
      exact Int.mul_pos_of_neg_of_neg f f
  · have eq := congrArg (times (determinant x z)) (det_resolve x z w)
    simpa only [times,shift,Int.mul_add,Int.mul_assoc] using eq

theorem Inner.from_base (lx : Linked b p q x) (lz : Linked b p q z)
    (det : determinant x z ≠ 0)
    (base : Member p q l (times A x) k) (ha : 0 < A) (le : A < k)
    (off : IntegerCell p q l w) (outside : 0 < determinant x z * determinant x w) :
    ∃ v d, 0 < d ∧ Member p q l v d ∧ Inner b p q v d := by
  obtain ⟨c,a,b,hc,hb,eq⟩ := off_axis outside
  let M := (a.natAbs:Int)+b+1
  have hm : 0 < M := by dsimp [M]; omega
  have mem := (base.scale (Int.le_of_lt hm)).add (Member.scale off (Int.le_of_lt hc))
  rw [Int.mul_one,eq] at mem
  have hA : M*A+a > 0 := by
    have h := Int.mul_le_mul_of_nonneg_left (show 1 ≤ A by omega) (Int.le_of_lt hm)
    have : -M < a := by dsimp [M]; omega
    omega
  have hK : M*A+a+b < M*k+c := by
    have h := Int.mul_le_mul_of_nonneg_left (show A+1 ≤ k by omega) (Int.le_of_lt hm)
    rw [Int.mul_add,Int.mul_one] at h
    have : a+b < M := by dsimp [M]; omega
    omega
  refine ⟨_,_,Int.add_pos (Int.mul_pos hm (by omega)) hc,mem,?_⟩
  apply Inner.triangle lx lz det hA hb hK
  simp only [shift,times]; grind

end Arena.Slope
