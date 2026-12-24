import Arena.FiniteMask

/-! Effective long tubes. Away from the common disk, every transverse
projection is past its clipping threshold. A longitudinal period then
preserves the full data, including the exceptional set. -/

namespace Arena.Finite.Mask

open Point Alt Slope

structure Axis (L : Nat) (n X : Site) : Prop where
  nn : n ≠ O
  nx : X ≠ O
  bn : radius n ≤ L
  bx : radius X ≤ L
  orth : projection n X = 0
  det : determinant n X ≠ 0

def Tube (n X : Site) (W : Nat) (t : Int) (x : Site) : Prop :=
  (projection n x).natAbs ≤ W ∧ t ≤ projection X x

variable {ns ms : List Site} {p q D r L d W k R M : Nat} {n m X x y z : Site}
  {t : Int} {c : Signed} {A B : Region} {T : Site → Prop}

theorem axis_exists (nn : n ≠ O) (bn : radius n ≤ L) (x : Site) :
    ∃ X, Axis L n X ∧ 0 ≤ projection X x := by
  have pos := self_pos nn
  have small : radius (perp n) ≤ L := by simpa [perp,radius,Nat.add_comm] using bn
  have orth : projection n (perp n) = 0 := by simp only [projection,perp]; grind
  have det : determinant n (perp n) = projection n n := by
    simp only [projection,perp,determinant]; grind
  have ne : perp n ≠ O := by
    intro e
    rw [e,show determinant n O = 0 by simp [determinant,O]] at det
    omega
  by_cases h : 0 ≤ projection (perp n) x
  · exact ⟨perp n,⟨nn,ne,bn,small,orth,by omega⟩,h⟩
  · refine ⟨neg (perp n),⟨nn,?_,bn,?_,?_,?_⟩,?_⟩
    · intro e
      exact ne (by simpa [neg,O,Prod.ext_iff] using e)
    · simpa only [neg,radius,Int.natAbs_neg] using small
    · simp only [projection,perp,neg]; grind
    · rw [show determinant n (neg (perp n)) = -determinant n (perp n) by
        simp only [determinant,neg]; grind]
      omega
    · rw [projection_neg]
      omega

theorem Axis.normal (u : Axis L n X) (x : Site) (k : Nat) :
    projection n (shift x (times k X)) = projection n x := by
  rw [projection_shift,show projection n (times k X) = _ from projection_sc n k X,
    u.orth,Int.mul_zero,Int.add_zero]

theorem Axis.forward (u : Axis L n X) (x : Site) (k : Nat) :
    projection X x ≤ projection X (shift x (times k X)) := by
  rw [projection_shift,show projection X (times k X) = _ from projection_sc X k X]
  have := Int.mul_nonneg (Int.natCast_nonneg k) (Int.le_of_lt (self_pos u.nx))
  omega

theorem Axis.transverse (u : Axis L n X) (hm : radius m ≤ L)
    (det : determinant n m ≠ 0) (h : Tube n X (W+L) (limit L W d) x) :
    d + L*L < (projection m x).natAbs := by
  apply Nat.lt_of_not_ge
  intro small
  have near : NearBox n m (W+L+d+L*L) x := by
    obtain ⟨a,_⟩ := h
    exact ⟨by omega,by omega⟩
  have low := Nat.le_trans (NearBox.radius_bound det near)
    (Nat.mul_le_mul_right _ (Nat.add_le_add u.bn hm))
  have cost := Nat.le_trans (projection_size X x) (Nat.mul_le_mul u.bx low)
  obtain ⟨_,hi⟩ := h
  unfold limit at hi
  omega

theorem Axis.one (u : Axis L n X) (hm : radius m ≤ L)
    (h : Tube n X (W+L) (limit L W d) x) :
    clip d (projection m x) = clip d (projection m (shift x X)) := by
  rw [projection_shift]
  by_cases det : determinant n m = 0
  · have eq : determinant m n = 0 := by
      unfold determinant at det ⊢
      grind
    have := parallel_cost u.nn eq X
    rw [u.orth,Int.natAbs_zero,Nat.mul_zero] at this
    rw [show projection m X = 0 by omega,Int.add_zero]
  · have a := u.transverse hm det h
    have b := Nat.le_trans (projection_size m X) (Nat.mul_le_mul hm u.bx)
    unfold clip
    omega

theorem Axis.steps (u : Axis L n X) (hm : radius m ≤ L)
    (h : Tube n X (W+L) (limit L W d) x) (k : Nat) :
    clip d (projection m x) = clip d (projection m (shift x (times k X))) := by
  induction k with
  | zero => simp [shift_O]
  | succ k ih =>
    rw [Int.natCast_succ,times_add,times_one,← shift_assoc]
    apply ih.trans
    exact u.one hm ⟨by rw [u.normal]; exact h.1,Int.le_trans h.2 (u.forward _ _)⟩

theorem Axis.sync (u : Axis (size ns ms) n X)
    (h : Tube n X (W+size ns ms) (limit (size ns ms) W d) x) (div : p*q ∣ k) :
    Same (basis ns ms) p q d x (shift x (times k X)) := by
  refine ⟨?_,?_,fun m hm => u.steps (atlasSize_le hm) h k⟩
  · obtain ⟨a,eq⟩ := Nat.dvd_trans (Nat.dvd_mul_right p q) div
    have e : (k:Int)*X.1 = ((a:Int)*X.1)*p := by rw [eq,Int.natCast_mul]; grind
    simp only [shift,times,residue,e,Int.add_mul_emod_self_right]
  · obtain ⟨a,eq⟩ := Nat.dvd_trans (Nat.dvd_mul_left q p) div
    have e : (k:Int)*X.2 = ((a:Int)*X.2)*q := by rw [eq,Int.natCast_mul]; grind
    simp only [shift,times,residue,e,Int.add_mul_emod_self_right]

theorem Axis.clear (u : Axis (size ns ms) n X)
    (h : Tube n X (W+size ns ms) (limit (size ns ms) W (depth D r)) x)
    (side : size ns ms * r < (projection n x).natAbs) : ¬ Exceptions ms r x := by
  rintro (small|⟨m,hm,ne,near⟩)
  · exact Nat.not_le_of_lt side (Nat.le_trans (projection_size n x) (Nat.mul_le_mul u.bn small))
  by_cases det : determinant n m = 0
  · exact Nat.not_le_of_lt side (Nat.le_trans (parallel_cost ne det x) (Nat.mul_le_mul u.bn near))
  · have far := u.transverse (atlasSize_le (basis_right hm)) det h
    unfold depth at far
    omega

theorem Axis.tube_large (u : Axis L n X) (near : (projection n x).natAbs ≤ r)
    (pos : 0 ≤ projection X x) (big : (L+L)*(r+M) < radius x) :
    (M:Int) < projection X x := by
  apply Int.lt_of_not_ge
  intro h
  have box : NearBox n X (r+M) x := ⟨by omega,by omega⟩
  exact Nat.not_le_of_lt big (Nat.le_trans (NearBox.radius_bound u.det box)
    (Nat.mul_le_mul_right _ (Nat.add_le_add u.bn u.bx)))

end Arena.Finite.Mask
