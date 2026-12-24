import Arena.TiltSurround

/-! A rational point q on a genuine face has just one ray of normal
directions. Every direction of strictly decreasing support therefore
penetrates the interior by a sufficiently small rational step. -/
namespace Arena.Slope

variable {b : Field} {p q D r : Nat} {s t x y v w a z i e : Site}
  {F H d f g : Signed} {l : Template} {k c A B : Int}

def Sits (b : Field) (p q : Nat) (v : Site) (k : Int) (i : Site) :=
  ∀ w, Linked b p q w → k*dot w i ≤ dot v i

structure Exposed (b : Field) (p q : Nat) (v : Site) (k : Int) (t : Site) : Prop where
  pos : 0 < k
  anchor : Anchor b p q v k
  sits : Sits b p q v k t
  ray : ∀ i, i ≠ O → Sits b p q v k i → ∃ j : Int, 0 < j ∧ i = times j t

theorem gap_sized {P : Site → Prop} {R : Nat}
    (bounded : ∀ a, P a → radius a ≤ R)
    (strict : ∀ i, i ≠ O → ∃ a, P a ∧ 0 < dot a i) (x : Site) (ne : x ≠ O) :
    ∃ a, P a ∧ 0 < dot a x ∧ (radius x:Int) ≤ gapSize R 1 * dot a x := by
  obtain ⟨a,ma,pos⟩ := strict x ne
  obtain ⟨w,mw,mx⟩ := intMax P (fun z => dot z x) a ma (R*radius x:Nat) (by
    intro z mz
    have := Nat.le_trans (dot_radius z x) (Nat.mul_le_mul_right _ (bounded z mz)); omega)
  have plus : 0 < dot w x := Int.lt_of_lt_of_le pos (mx a ma)
  refine ⟨w,mw,plus,?_⟩
  have sm := gap_bound (C:=(dot w x).natAbs) bounded strict (x:=x) (by
    intro z mz; have := mx z mz; omega)
  have eq : gapSize R (dot w x).natAbs = gapSize R 1 * (dot w x).natAbs := by
    unfold gapSize; grind
  rw [eq] at sm
  have hi := Int.ofNat_le.mpr sm
  rwa [Int.natCast_mul,Int.natAbs_of_nonneg (Int.le_of_lt plus)] at hi

theorem Exposed.strict (h : Exposed b p q v k t) (ha : 0 < dot a t)
    (i : Site) (ni : i ≠ O) :
    0 < dot a i ∨ ∃ w, Linked b p q w ∧ dot v i < k*dot w i := by
  by_cases z : Sits b p q v k i
  · obtain ⟨j,hj,rfl⟩ := h.ray i ni z
    left; rw [dot_times]; exact Int.mul_pos hj ha
  · right
    apply Classical.byContradiction; intro bad
    exact z (fun w lw => Int.le_of_not_gt (fun e => bad ⟨w,lw,e⟩))

theorem Exposed.effective (h : Exposed b p q v k t) (u : Setting b p q D d)
    (ha : 0 < dot a t) :
    ∃ M : Nat, ∀ i, i ≠ O → dot a i ≤ 0 →
      ∃ w, Linked b p q w ∧ dot v i < k*dot w i ∧
        (radius i:Int) ≤ M*(k*dot w i-dot v i) := by
  let P := fun z => z = a ∨ ∃ w, Linked b p q w ∧ z = vec v (times k w)
  let R := radius a + (radius v + k.natAbs*budgetRadius p q)
  have bd (z : Site) (hz : P z) : radius z ≤ R := by
    rcases hz with rfl|⟨w,lw,rfl⟩
    · dsimp [R]; omega
    · have h1 := vec_rad v (times k w)
      rw [radius_times] at h1
      have := Nat.mul_le_mul_left k.natAbs (lw.radius_bound u)
      dsimp [R]; omega
  have cover (i : Site) (ni : i ≠ O) : ∃ z, P z ∧ 0 < dot z i := by
    rcases h.strict ha i ni with a|⟨w,lw,gt⟩
    · exact ⟨_,.inl rfl,a⟩
    · exact ⟨_,.inr ⟨w,lw,rfl⟩,by rw [gap_point]; omega⟩
  refine ⟨gapSize R 1,?_⟩
  intro i ni le
  obtain ⟨z,hz,pos,small⟩ := gap_sized bd cover i ni
  rcases hz with rfl|⟨w,lw,rfl⟩
  · omega
  rw [gap_point] at pos small
  exact ⟨_,lw,by omega,small⟩

theorem Exposed.inward (h : Exposed b p q v k t) (u : Setting b p q D d)
    (hc : 0 < c) (inward : k*dot w t < c*dot v t) :
    ∃ M : Int, 0 < M ∧ Inner b p q (shift (times M v) w) (M*k+c) := by
  let a := vec (times k w) (times c v)
  have val (i : Site) : dot a i = c*dot v i - k*dot w i := by
    rw [gap_point,dot_left]
  obtain ⟨B,hB⟩ := h.effective u (a:=a) (by rw [val]; omega)
  let C := (radius w:Int)+c*budgetRadius p q
  let M := C*B+1
  have bc : 0 ≤ c*(budgetRadius p q:Int) := Int.mul_nonneg (Int.le_of_lt hc) (by omega)
  have pc : 0 ≤ C := by unfold C; omega
  have pm : 0 < M := by
    have := Int.mul_nonneg pc (show 0 ≤ (B:Int) by omega)
    dsimp only [M]; omega
  refine ⟨M,pm,?_⟩
  intro i ni
  rw [dot_symm (shift _ _) i,dot_shift,dot_times,dot_symm i v,dot_symm i w]
  by_cases vgood : 0 < dot a i
  · rw [val] at vgood
    obtain ⟨z,lz,high⟩ := h.anchor i
    have ht := Int.mul_le_mul_of_nonneg_left high (Int.le_of_lt hc)
    have le : k*dot w i < k*(c*dot z i) := by
      rw [show k*(c*dot z i) = c*(k*dot z i) by grind]; omega
    have gt := Int.lt_of_mul_lt_mul_left le (Int.le_of_lt h.pos)
    have hM := Int.mul_le_mul_of_nonneg_left high (Int.le_of_lt pm)
    exact ⟨z,lz,by rw [Int.add_mul (M*k) c,Int.mul_assoc M k]; omega⟩
  obtain ⟨z,lz,gt,small⟩ := hB i ni (Int.le_of_not_gt vgood)
  have b1 := dot_radius w i
  have b2 := Nat.le_trans (dot_radius z i) (Nat.mul_le_mul_right _ (lz.radius_bound u))
  have g : dot w i - c*dot z i ≤ C*radius i := by
    have h1 : dot w i ≤ (radius w:Int)*radius i := by rw [← Int.natCast_mul]; omega
    have h2 : -(dot z i) ≤ (budgetRadius p q:Int)*radius i := by rw [← Int.natCast_mul]; omega
    have h3 := Int.mul_le_mul_of_nonneg_left h2 (Int.le_of_lt hc)
    rw [Int.mul_neg,← Int.mul_assoc] at h3
    unfold C; rw [Int.add_mul]; omega
  have e := Int.mul_le_mul_of_nonneg_left small pc
  rw [← Int.mul_assoc] at e
  refine ⟨z,lz,?_⟩
  rw [Int.add_mul (M*k) c]
  have ident : M*(k*dot z i-dot v i) = M*k*dot z i - M*dot v i := by grind
  have gap := Int.lt_of_le_of_lt (Int.le_trans g e)
    (Int.mul_lt_mul_of_pos_right (show C*B < M by dsimp [M]; omega)
      (show 0 < k*dot z i-dot v i by omega))
  rw [ident] at gap; omega

end Arena.Slope
