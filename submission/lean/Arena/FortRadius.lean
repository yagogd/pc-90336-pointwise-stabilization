import Arena.FortSearch

/-!
# A finite set of test normals

Use a spare residue modulo the number of labels plus one to remove a unit
of slack from every edge. A rational approximation to the closest-point
direction provides the slack inequalities within a finite ball.
-/
namespace Arena

def labelScale (p q : Nat) := (residuesBox p q).length + 1
def dirRadius (p q : Nat) := 4 * labelScale p q

private def roundLevel (a k f : Nat) := f/a + if f%a < k then 0 else 1

private theorem level_bounds {a k f : Nat} (ha : 0 < a) (hk : k < a) (gap : f%a ≠ k) :
    a * roundLevel a k f + k < f + a ∧ f < a * roundLevel a k f + k := by
  have hlo := Nat.mod_add_div f a
  have hhi := Nat.mod_lt f ha
  unfold roundLevel
  split <;> simp only [Nat.mul_add, Nat.mul_zero, Nat.mul_one] <;> omega

private theorem round_step {a k f g : Nat} {d : Int} (ha : 0 < a) (hk : k < a)
    (gf : f%a ≠ k) (gg : g%a ≠ k) (step : (g : Int) ≤ f + (a : Int)*d + 1) :
    (roundLevel a k g : Int) ≤ roundLevel a k f + d := by
  have left := (level_bounds ha hk gg).1
  have right := (level_bounds ha hk gf).2
  have lt : (roundLevel a k g : Int) < roundLevel a k f + d + 1 := by
    apply Int.lt_of_mul_lt_mul_left _ (show (0:Int) ≤ a by omega)
    rw [Int.mul_add, Int.mul_one, Int.mul_add, ← Int.natCast_mul, ← Int.natCast_mul]
    omega
  omega

/-- The skipped remainder is common to all residues. Rounding with a cut
there prevents an extra unit from crossing any rounding threshold. -/
theorem Offers.deslack {b f : Field} {p q : Nat} {n : Site}
    (per : Axial f p q) (hp : 0 < p) (hq : 0 < q)
    (h : Offers b n (labelScale p q) 1 (labelScale p q * offerLimit p q n) f) :
    HalfFort b n := by
  let a := labelScale p q
  have ha : 0 < a := Nat.succ_pos _
  have hmod : Axial (fun x => f x % a) p q :=
    fun x i j => congrArg (fun m => m % a) (per x i j)
  obtain ⟨k, hk, gap⟩ := missing_label hmod hp hq
  have ke : k < a := Nat.lt_succ_of_le hk
  let v : Field := fun x => roundLevel a k (f x)
  have hv : Axial v p q := fun x i j => congrArg (roundLevel a k) (per x i j)
  have new : Offers b n 1 0 (offerLimit p q n) v := by
    obtain ⟨x, hx⟩ := h.1
    have kp : 0 < k := by
      have hh := gap x
      simp [hx] at hh
      omega
    refine ⟨⟨x, by simp [v, roundLevel, hx, kp]⟩, ?_⟩
    intro y hy
    have small : f y < a * offerLimit p q n := by
      have h1 : f y < a * v y + k := (level_bounds ha ke (gap y)).2
      have h2 := Nat.mul_le_mul_left a (show v y + 1 ≤ offerLimit p q n from hy)
      rw [Nat.mul_succ] at h2
      omega
    apply Nat.le_trans _ (h.2 y small)
    apply Nat.add_le_add_left
    have down (z : Site) : badEdge n 1 0 v y z ≤ badEdge n a 1 f y z := by
      simp only [badEdge, Int.natCast_one, Int.one_mul, Int.natCast_zero, Int.add_zero]
      split
      · exact Nat.zero_le _
      · rename_i hn
        split
        · rename_i step
          exact False.elim (hn (round_step ha ke (gap y) (gap z) step))
        · exact Nat.le_refl _
    exact incoming_mono down y
  exact new.halfFort hv hp hq

private theorem duplicate (Q : Nat) (f : Nat → Nat) (h : ∀ i, f i < Q) :
    ∃ i j, i < j ∧ j ≤ Q ∧ f i = f j := by
  apply Classical.byContradiction
  intro no
  have unique : ((List.range (Q+1)).map f).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    apply List.pairwise_lt_range.imp_of_mem
    intro i j _ hj lt eq
    exact no ⟨i, j, lt, Nat.le_of_lt_succ (List.mem_range.mp hj), eq⟩
  have sub : (List.range (Q+1)).map f ⊆ List.range Q := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact List.mem_range.mpr (h i)
  have := unique.length_le_of_subset sub
  simp at this
  omega

private def closeSlope (Q M k z n : Int) :=
  -M ≤ Q * (M*n - k*z) ∧ Q * (M*n - k*z) ≤ M

private theorem approximate (Q : Nat) (hQ : 1 < Q) (M z : Int) (hm : 0 < M)
    (hz : -M ≤ z ∧ z ≤ M) :
    ∃ k n : Int, 0 < k ∧ k ≤ Q ∧ n.natAbs ≤ Q ∧ closeSlope Q M k z n := by
  let s (i : Nat) := ((i : Int) * z) % M
  let bucket (i : Nat) := (Q : Int) * s i / M
  have bnd (i : Nat) : 0 ≤ bucket i ∧ bucket i < Q := by
    have r : 0 ≤ s i := Int.emod_nonneg _ (by omega)
    have lt : s i < M := Int.emod_lt_of_pos _ hm
    exact ⟨(Int.le_ediv_iff_mul_le hm).mpr
      (by rw [Int.zero_mul]; exact Int.mul_nonneg (by omega) r),
      (Int.ediv_lt_iff_lt_mul hm).mpr (Int.mul_lt_mul_of_pos_left lt (by omega))⟩
  obtain ⟨i, j, lt, hq, eq⟩ := duplicate Q (fun i => (bucket i).toNat)
    (fun i => by have := bnd i; omega)
  have same : bucket i = bucket j := by have := bnd i; have := bnd j; omega
  have lower (l : Nat) : bucket l * M ≤ (Q : Int)*s l :=
    (Int.le_ediv_iff_mul_le hm).mp (Int.le_refl _)
  have upper (l : Nat) : (Q : Int)*s l < bucket l * M + M := by
    rw [show bucket l * M + M = (bucket l+1) * M by rw [Int.add_mul, Int.one_mul]]
    exact (Int.ediv_lt_iff_lt_mul hm).mp (show bucket l < bucket l + 1 by omega)
  let k := (j : Int) - i
  let n := (j : Int)*z / M - (i : Int)*z / M
  have error : M*n - k*z = s i - s j := by
    have hi : s i + M*((i : Int)*z/M) = (i : Int)*z := Int.emod_add_mul_ediv _ _
    have hj : s j + M*((j : Int)*z/M) = (j : Int)*z := Int.emod_add_mul_ediv _ _
    simp only [n, k, Int.mul_sub, Int.sub_mul]
    omega
  have close : closeSlope Q M k z n := by
    have lo := lower i
    have up := upper i
    rw [same] at lo up
    have := lower j
    have := upper j
    unfold closeSlope
    rw [error, Int.mul_sub]
    omega
  have pos : 0 < k := by unfold k; omega
  have small : n.natAbs ≤ Q := by
    have si : 0 ≤ s i := Int.emod_nonneg _ (by omega)
    have sj : 0 ≤ s j := Int.emod_nonneg _ (by omega)
    have ui : s i < M := Int.emod_lt_of_pos _ hm
    have uj : s j < M := Int.emod_lt_of_pos _ hm
    have lo := Int.mul_le_mul_of_nonneg_left hz.1 (Int.le_of_lt pos)
    have up := Int.mul_le_mul_of_nonneg_left hz.2 (Int.le_of_lt pos)
    rw [Int.mul_neg, Int.mul_comm k M] at lo
    rw [Int.mul_comm k M] at up
    have bg : n < k+1 := by
      apply Int.lt_of_mul_lt_mul_left _ (Int.le_of_lt hm)
      rw [Int.mul_add, Int.mul_one]
      omega
    have sm : -k-1 < n := by
      apply Int.lt_of_mul_lt_mul_left _ (Int.le_of_lt hm)
      rw [Int.mul_sub, Int.mul_neg, Int.mul_one]
      omega
    have : k ≤ Q := by unfold k; omega
    omega
  exact ⟨k,n,pos,by unfold k; omega,small,close⟩

private theorem dominant (Q : Nat) (M z k : Int) (hm : 0 < M) (hz : (z.natAbs : Int) = M)
    (hk : 0 < k) (kb : k ≤ Q) :
    ∃ n : Int, n ≠ 0 ∧ n.natAbs ≤ Q ∧ closeSlope Q M k z n := by
  by_cases pos : 0 ≤ z
  · refine ⟨k, by omega, by omega, ?_⟩
    rw [show z = M by omega]
    simp [closeSlope, Int.mul_comm M k, Int.le_of_lt hm]
  · refine ⟨-k, by omega, by omega, ?_⟩
    rw [show z = -M by omega]
    simp [closeSlope, Int.mul_neg, Int.mul_comm M k, Int.le_of_lt hm]

def boxSize (x : Site) : Nat := max x.1.natAbs x.2.natAbs

private theorem approxDirection (Q : Nat) (hQ : 1 < Q) (z : Site)
    (M : Int) (hm : 0 < M) (eq : (boxSize z : Int) = M) :
    ∃ (k : Int) (n : Site), 0 < k ∧ k ≤ Q ∧ n ≠ O ∧ boxSize n ≤ Q ∧
      closeSlope Q M k z.1 n.1 ∧ closeSlope Q M k z.2 n.2 := by
  unfold boxSize at eq
  by_cases first : z.2.natAbs ≤ z.1.natAbs
  · obtain ⟨k,j,hk,bk,bj,cj⟩ := approximate Q hQ M z.2 hm (by omega)
    obtain ⟨i,ni,bi,ci⟩ := dominant Q M z.1 k hm (by omega) hk bk
    exact ⟨k,(i,j),hk,bk,by simp [O,ni],by simp [boxSize, Nat.max_le,bi,bj],ci,cj⟩
  · obtain ⟨k,i,hk,bk,bi,ci⟩ := approximate Q hQ M z.1 hm (by omega)
    obtain ⟨j,nj,bj,cj⟩ := dominant Q M z.2 k hm (by omega) hk bk
    exact ⟨k,(i,j),hk,bk,by simp [O,nj],by simp [boxSize, Nat.max_le,bi,bj],ci,cj⟩

private theorem componentBound {Q M k z n : Int} (h : closeSlope Q M k z n) (x : Int) :
    -(M * (x.natAbs : Int)) ≤ Q * (M*n - k*z) * x := by
  by_cases hx : 0 ≤ x
  · rw [show (x.natAbs : Int) = x by omega, ← Int.neg_mul]
    exact Int.mul_le_mul_of_nonneg_right h.1 hx
  · have := Int.mul_le_mul_of_nonneg_right h.2 (show 0 ≤ -x by omega)
    rw [Int.mul_neg, Int.mul_neg] at this
    rw [show (x.natAbs : Int) = -x by omega, Int.mul_neg]
    omega

private theorem dotBound {Q M k : Int} {z n : Site}
    (a : closeSlope Q M k z.1 n.1) (b : closeSlope Q M k z.2 n.2) (x : Site) :
    -(M * (radius x : Int)) ≤ Q * (M * projection n x - k * projection z x) := by
  have h := Int.add_le_add (componentBound a x.1) (componentBound b x.2)
  have eq : Q * (M * projection n x - k * projection z x) =
      Q * (M * n.1 - k * z.1) * x.1 + Q * (M * n.2 - k * z.2) * x.2 := by
    unfold projection
    grind
  rw [eq, radius, Int.natCast_add, Int.mul_add]
  omega

def normSq (x : Site) : Nat := (x.1*x.1 + x.2*x.2).toNat
def offset (x z : Site) : Site := (x.1-z.1, x.2-z.2)

private theorem sq_small (a T : Int) (h : (a.natAbs : Int) ≤ T) :
    a*a ≤ T*(a.natAbs : Int) := by
  have := Int.mul_le_mul_of_nonneg_right h (show (0:Int) ≤ a.natAbs by omega)
  by_cases hn : 0 ≤ a
  · rw [show (a.natAbs : Int) = a by omega] at this ⊢
    exact this
  · rw [show (a.natAbs : Int) = -a by omega] at this ⊢
    rwa [Int.neg_mul_neg] at this

private theorem sq_nonneg (x : Int) : 0 ≤ x*x := by
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · have := Int.mul_nonneg (show 0 ≤ -x by omega) (show 0 ≤ -x by omega)
    rw [Int.neg_mul_neg] at this
    exact this

private theorem closest_dot {x z : Site} (closest : normSq z ≤ normSq x)
    (T : Int) (small : (radius (offset x z) : Int) ≤ T) :
    -(T * (radius (offset x z) : Int)) ≤ 2 * projection z (offset x z) := by
  let d := offset x z
  have left := sq_small d.1 T (by change (radius d : Int) ≤ T at small; unfold radius at small; omega)
  have right := sq_small d.2 T (by change (radius d : Int) ≤ T at small; unfold radius at small; omega)
  have ident : x.1*x.1 + x.2*x.2 =
      z.1*z.1 + z.2*z.2 + 2 * projection z d + d.1*d.1 + d.2*d.2 := by
    simp only [projection, d, offset]
    grind
  have := sq_nonneg x.1
  have := sq_nonneg x.2
  unfold normSq at closest
  change -(T * (radius d : Int)) ≤ 2 * projection z d
  rw [radius, Int.natCast_add, Int.mul_add]
  omega

private theorem projected_cost {M A k D H r T : Int} (hm : 0 < M) (ha : 0 < A)
    (hk : 0 < k) (hr : 0 ≤ r) (large : 2*A*k*T ≤ M)
    (approx : -(M*r) ≤ 4*A*(M*D - k*H)) (closest : -(T*r) ≤ 2*H) :
    r ≤ 2 * (A*D + r) := by
  have big := Int.mul_le_mul_of_nonneg_right large hr
  have twice := Int.mul_le_mul_of_nonneg_left closest
    (Int.le_of_lt (Int.mul_pos (Int.mul_pos (by decide : (0:Int)<2) ha) hk))
  have source : -(M*r) ≤ 4*A*(k*H) := by
    rw [show 4*A*(k*H) = 2*A*k*(2*H) by grind]
    apply Int.le_trans _ twice
    rw [show 2*A*k*-(T*r) = -(2*A*k*T*r) by grind]
    omega
  have ok : 0 ≤ 2*A*D+r := by
    apply Int.le_of_mul_le_mul_left _ (show (0:Int) < 2*M by omega)
    rw [Int.mul_zero,
      show 2*M*(2*A*D+r) = 4*A*(M*D-k*H) + 4*A*(k*H) + 2*(M*r) by grind]
    omega
  rw [show 2*A*D = 2*(A*D) by grind] at ok
  omega

private theorem offset_dot (n x z : Site) :
    projection n (offset x z) = projection n x - projection n z := by
  simp only [projection, offset, Int.mul_sub]
  omega

private theorem offset_step {x y : Site} (e : Adj x y) (z : Site) :
    radius (offset y z) ≤ radius (offset x z) + 1 := by
  rcases e with rfl | rfl | rfl | rfl <;>
    simp only [radius, offset, E, W, N, S] <;> omega

private def price (A : Nat) (n z x : Site) : Int :=
  A * projection n (offset x z) + radius (offset x z)

private theorem price_step {x y : Site} (e : Adj x y) (n z : Site) (A : Nat) :
    price A n z y ≤ price A n z x + (A : Int)*(projection n y - projection n x) + 1 := by
  have := offset_step e z
  simp only [price, offset_dot, Int.mul_sub]
  omega

private theorem local_offers {F : Region} {b : Field} {z n : Site} {A T L : Nat}
    (fort : Fort b F) (fz : F z = true) (big : 2*L ≤ T)
    (safe : ∀ x, F x = true → radius (offset x z) ≤ T →
      (radius (offset x z) : Int) ≤ 2 * price A n z x) :
    ∃ f, Offers b n A 1 L f := by
  let f : Field := fun x => if F x = true ∧ radius (offset x z) ≤ T
    then (price A n z x).toNat else L
  have exactPrice (x : Site) (hx : F x = true) (small : radius (offset x z) ≤ T) :
      (f x : Int) = price A n z x := by
    have := safe x hx small
    simp only [f, hx, small, and_self, ↓reduceIte]
    omega
  refine ⟨f, ⟨z, by simp [f, fz, price, radius, projection, offset]⟩, ?_⟩
  intro x hx
  have inside : F x = true ∧ radius (offset x z) ≤ T := by
    by_cases g : F x = true ∧ radius (offset x z) ≤ T
    · exact g
    · simp [f, g] at hx
  have ex := exactPrice x inside.1 inside.2
  have bound := safe x inside.1 inside.2
  have lower (y : Site) (adj : Adj x y) : badEdge n A 1 f x y ≤ outside F y := by
    by_cases fy : F y = true
    · have step := offset_step adj z
      have ey := exactPrice y fy (by omega)
      have priceY := price_step adj n z A
      simp only [badEdge, ex, ey, Int.natCast_one, ite_eq_left priceY]
      exact Nat.zero_le _
    · simp only [badEdge, outside, ite_eq_right fy]
      split <;> omega
  apply Nat.le_trans _ (fort.2 x inside.1)
  apply Nat.add_le_add_left
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (lower (E x) (.inl rfl))
    (lower (W x) (.inr (.inl rfl)))) (lower (N x) (.inr (.inr (.inl rfl)))))
      (lower (S x) (.inr (.inr (.inr rfl))))

def localRange (p q : Nat) :=
  2 * (labelScale p q * (labelScale p q * (2 * dirRadius p q + 1)))

def fortRadius (p q : Nat) :=
  2 * labelScale p q * dirRadius p q * localRange p q

private theorem normal_limit {p q : Nat} {n : Site} (hn : boxSize n ≤ dirRadius p q) :
    2 * (labelScale p q * offerLimit p q n) ≤ localRange p q := by
  have h : radius n + 1 ≤ 2 * dirRadius p q + 1 := by
    unfold boxSize at hn
    unfold radius
    omega
  exact Nat.mul_le_mul_left 2
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h))

/-- Quantitative replacement of a far-away fort by a half-plane fort. The
nearest point only needs to be examined in a finite neighbourhood. -/
theorem far_fort {b : Field} {p q : Nat} (per : Axial b p q) (hp : 0 < p) (hq : 0 < q)
    (F : Region) (fort : Fort b F) (far : ∀ x, F x = true → fortRadius p q < boxSize x) :
    ∃ n : Site, n ≠ O ∧ boxSize n ≤ dirRadius p q ∧ HalfFort b n := by
  obtain ⟨y, fy⟩ := fort.1
  obtain ⟨z, fz, closest⟩ := min_at (fun x => F x = true) normSq y fy
  let A := labelScale p q
  let Q := dirRadius p q
  let T := localRange p q
  let M := (boxSize z : Int)
  have big : 2 * A * Q * T < boxSize z := far z fz
  have mpos : 0 < M := by unfold M; omega
  have apos : 0 < A := Nat.succ_pos _
  have qeq : (Q : Int) = 4 * (A : Int) := by
    change (↑(4 * A) : Int) = _
    simp
  obtain ⟨k, n, kpos, kb, nz, small, c1, c2⟩ :=
    approxDirection Q (by omega) z M mpos rfl
  have large : 2 * (A : Int) * k * T ≤ M := by
    have scaled : 2 * (A : Int) * Q * T < M := by
      have cast : (↑(2*A*Q*T) : Int) < M := by unfold M; omega
      simpa only [Int.natCast_mul, Int.cast_ofNat_Int] using cast
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_right
      (Int.mul_le_mul_of_nonneg_left kb (by omega)) (by omega)) (Int.le_of_lt scaled)
  have safe (x : Site) (fx : F x = true) (near : radius (offset x z) ≤ T) :
      (radius (offset x z) : Int) ≤ 2 * price A n z x := by
    have approx := dotBound c1 c2 (offset x z)
    rw [qeq] at approx
    have cl := closest_dot (closest x fx) (T : Int) (by omega)
    exact projected_cost mpos (by omega) kpos (by omega) large approx cl
  obtain ⟨f, hf⟩ := local_offers fort fz (normal_limit small) safe
  obtain ⟨g, hg, offer⟩ := hf.periodic per
  exact ⟨n, nz, small, Offers.deslack hg hp hq offer⟩

/-! ## Converse by translations, and the total finite decision -/

theorem Fort.translated {b : Field} {F : Region} {z : Site} (h : Fort b F)
    (hz : Period b z) : Fort b (fun x => F (shift x z)) := by
  obtain ⟨x, hx⟩ := h.1
  refine ⟨⟨offset x z, ?_⟩, ?_⟩
  · simpa [offset, shift] using hx
  · intro y hy
    have v := h.2 (shift y z) hy
    rw [hz, ← shift_inc] at v
    exact v

theorem negativePeriod {b : Field} {p q : Nat} {n : Site} (per : Axial b p q)
    (hp : 0 < p) (hq : 0 < q) (ne : n ≠ O) :
    ∃ z, Period b z ∧ projection n z < 0 := by
  have ip : (0 : Int) < p := by omega
  have iq : (0 : Int) < q := by omega
  by_cases a : n.1 < 0
  · refine ⟨_, per.period 1 0, ?_⟩
    have := Int.mul_pos (show 0 < -n.1 by omega) ip
    simp only [projection, Int.zero_mul, Int.one_mul, Int.mul_zero, Int.neg_mul] at this ⊢
    omega
  by_cases c : 0 < n.1
  · refine ⟨_, per.period (-1) 0, ?_⟩
    have := Int.mul_pos c ip
    simp only [projection, Int.zero_mul, Int.one_mul, Int.mul_zero, Int.neg_mul, Int.mul_neg]
    omega
  by_cases d : n.2 < 0
  · refine ⟨_, per.period 0 1, ?_⟩
    have := Int.mul_pos (show 0 < -n.2 by omega) iq
    simp only [projection, Int.zero_mul, Int.one_mul, Int.mul_zero, Int.neg_mul] at this ⊢
    omega
  · refine ⟨_, per.period 0 (-1), ?_⟩
    have pos : 0 < n.2 := by
      have h : n.2 ≠ 0 := fun he => ne (Prod.ext (by simp only [O]; omega) he)
      omega
    have := Int.mul_pos pos iq
    simp only [projection, Int.zero_mul, Int.one_mul, Int.mul_zero, Int.neg_mul, Int.mul_neg]
    omega

theorem HalfFort.avoids_finite {b : Field} {p q : Nat} {n : Site}
    (h : HalfFort b n) (per : Axial b p q) (hp : 0 < p) (hq : 0 < q)
    (nz : n ≠ O) (s : List Site) : ¬ HitsAll b s := by
  obtain ⟨F, c, fort, floor⟩ := h
  obtain ⟨z, step, neg⟩ := negativePeriod per hp hq nz
  have many (k : Nat) : ∃ d, Period b d ∧ projection n d ≤ -(k : Int) := by
    induction k with
    | zero => exact ⟨O, period_zero b, by simp [O, projection]⟩
    | succ k ih =>
      obtain ⟨d, hd, low⟩ := ih
      exact ⟨_, hd.plus step, by rw [projection_shift]; omega⟩
  have high : ∃ M : Int, ∀ x ∈ s, projection n x ≤ M := by
    induction s with
    | nil => exact ⟨0, by simp⟩
    | cons x s ih =>
      obtain ⟨u, hu⟩ := ih
      refine ⟨max (projection n x) u, ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · omega
      · have := hu y hy
        omega
  obtain ⟨M, top⟩ := high
  obtain ⟨d, hd, low⟩ := many (M-c+1).toNat
  intro hits
  obtain ⟨x, hx, inside⟩ := hits _ (fort.translated hd)
  have first := floor (shift x d) inside
  rw [projection_shift] at first
  have := top x hx
  omega

/-- Every direction in the finite scan is nonzero. The zero normal cannot
describe a proper half-plane. -/
def passesForts (b : Field) (p q : Nat) : Bool :=
  (fortSquare (dirRadius p q)).all fun n =>
    decide (n = O) || !(hasHalfFort b p q n)

theorem passesForts_iff_square {b : Field} {p q : Nat} (per : Axial b p q)
    (hp : 0 < p) (hq : 0 < q) :
    passesForts b p q = true ↔ HitsAll b (fortSquare (fortRadius p q)) := by
  simp only [passesForts, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', mem_fortSquare]
  constructor
  · intro test F fort
    apply Classical.byContradiction
    intro miss
    have far (x : Site) (hx : F x = true) : fortRadius p q < boxSize x := by
      apply Nat.lt_of_not_ge
      intro near
      exact miss ⟨x, (mem_fortSquare _ _).mpr (Nat.max_le.mp near), hx⟩
    obtain ⟨n, ne, small, h⟩ := far_fort per hp hq F fort far
    have no := (test n (Nat.max_le.mp small)).resolve_left ne
    have yes := (hasHalfFort_iff per hp hq n).mpr h
    rw [yes] at no
    contradiction
  · intro hits n _
    by_cases ne : n = O
    · exact .inl ne
    right
    cases e : hasHalfFort b p q n with
    | false => rfl
    | true => exact False.elim (((hasHalfFort_iff per hp hq n).mp e).avoids_finite
        per hp hq ne _ hits)

theorem passesForts_iff_normals {b : Field} {p q : Nat} (per : Axial b p q)
    (hp : 0 < p) (hq : 0 < q) :
    passesForts b p q = true ↔ ∀ n : Site, n ≠ O → ¬ HalfFort b n := by
  constructor
  · intro test n ne fort
    exact fort.avoids_finite per hp hq ne _ ((passesForts_iff_square per hp hq).mp test)
  · intro no
    rw [passesForts_iff_square per hp hq]
    intro F fort
    apply Classical.byContradiction
    intro miss
    have far (x : Site) (hx : F x = true) : fortRadius p q < boxSize x := by
      apply Nat.lt_of_not_ge
      intro small
      exact miss ⟨x, (mem_fortSquare _ _).mpr (Nat.max_le.mp small), hx⟩
    obtain ⟨n, ne, _, proof⟩ := far_fort per hp hq F fort far
    exact no n ne proof

theorem passesForts_iff_finite {b : Field} {p q : Nat} (per : Axial b p q)
    (hp : 0 < p) (hq : 0 < q) :
    passesForts b p q = true ↔ ∃ s : List Site, HitsAll b s := by
  constructor
  · exact fun h => ⟨_, (passesForts_iff_square per hp hq).mp h⟩
  · rintro ⟨s, hits⟩
    exact (passesForts_iff_normals per hp hq).mpr
      (fun _ ne fort => fort.avoids_finite per hp hq ne s hits)

theorem passesForts_iff_activates {b : Field} {p q : Nat} (per : Axial b p q)
    (hp : 0 < p) (hq : 0 < q) :
    passesForts b p q = true ↔ ∃ s : List Site, Activates b s := by
  simp only [passesForts_iff_finite per hp hq, activates_iff_hits]

def fortTest (a : Input) : Bool := passesForts (background a) (width a) (height a)
def fortBound (p q : Nat) := toll (2*fortRadius p q+p+q) 0

theorem fortTest_spec (a : Input) :
    fortTest a = true ↔ ∃ s : List Site, Activates (background a) s :=
  passesForts_iff_activates (background_axial a) (Nat.succ_pos _) (Nat.succ_pos _)

theorem passesForts_bound {b : Field} {p q : Nat} (per : Axial b p q)
    (hp : 0 < p) (hq : 0 < q) (h : passesForts b p q = true) :
    OscillationBound b (fortBound p q) :=
  ((passesForts_iff_square per hp hq).mp h).oscillation per hp hq

theorem fortTest_sound {a : Input} (h : fortTest a = true) :
    OscillationBound (background a) (fortBound (width a) (height a)) ∧ Explosive (background a) := by
  have bound := passesForts_bound (background_axial a) (Nat.succ_pos _) (Nat.succ_pos _) h
  exact ⟨bound, bound.explosive⟩

end Arena
