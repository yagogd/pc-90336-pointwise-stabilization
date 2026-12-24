import Arena.PointArms
import Arena.AltStrip

/-!
Forcing positive paths by starting the strip test far away and aiming at
a finite section. The argument uses the entire complement of the positive
reachability set. Each target has a finite connecting path, sufficient for
the oriented intersection test.
-/
namespace Arena.Point

variable {b : Field} {P Q D : Site → Prop} {p q B : Nat} {n x y z u X Y : Site}

def From (P Q D : Site → Prop) (x : Site) : Prop :=
  ∃ s, D s ∧ Reach (fun y => ¬ P y ∧ Q y) s x

theorem positive_target (hb : Stable b) (test : Alt.Escape b B X Y x) (t : Int)
    (start : projection X x ≤ t)
    (zone : ∀ z, Alt.HalfStrip B X Y x z → projection X z ≤ t → Q z)
    (quota : ∀ z, Alt.HalfStrip B X Y x z → projection X z ≤ t → P z → Quota b P z)
    (seed : ∀ z, Alt.HalfStrip B X Y x z → projection X z ≤ t →
        t - radius X ≤ projection X z → D z ∧ ¬ P z) :
    From P Q D x := by
  apply Classical.byContradiction
  intro no
  let R (z : Site) := projection X z ≤ t ∧ ¬ From P Q D z
  have good (z : Site) (hz : R z) (inB : Alt.HalfStrip B X Y x z) : Quota b R z := by
    have qz := zone z inB hz.1
    have far : projection X z < t - radius X := by
      apply Int.lt_of_not_ge
      intro close
      obtain ⟨ds,pos⟩ := seed z inB hz.1 close
      exact hz.2 ⟨z,ds,.base ⟨pos,qz⟩⟩
    have cut (w : Site) (e : Adj z w) : projection X w ≤ t :=
      by have := projection_step X e; omega
    by_cases contact : P z
    · apply (quota z inB hz.1 contact).mono
      intro w e hw
      exact ⟨cut w e,fun ⟨_,_,a⟩ => a.finish.1 hw⟩
    · apply (quota_fort (whole hb) (x:=z) rfl).mono
      intro w e _
      refine ⟨cut w e,?_⟩
      rintro ⟨a,da,path⟩
      exact hz.2 ⟨a,da,path.step e.symm ⟨contact,qz⟩⟩
  obtain ⟨z,hz,_,high⟩ := test R ⟨start,no⟩ good (t - projection X x + 1)
  have := hz.1
  omega

def perp (u : Site) : Site := (-u.2,u.1)
def sc (m : Int) (u : Site) : Site := (m*u.1,m*u.2)

theorem projection_sc (n : Site) (m : Int) (u : Site) :
    projection n (sc m u) = m * projection n u := by
  simp only [projection,sc]; grind

theorem projection_perp (u : Site) : projection (perp u) u = 0 := by
  simp only [projection,perp]; grind

theorem perpendicular (u : Site) : determinant (neg u) (perp u) = -projection u u := by
  simp only [determinant,perp,neg,projection]; grind

private theorem positive_square {m : Int} (hn : m ≠ 0) : 0 < m*m := by
  by_cases a : 0 < m
  · exact Int.mul_pos a a
  · have := Int.mul_pos (show 0 < -m by omega) (show 0 < -m by omega)
    simpa only [Int.neg_mul_neg] using this

theorem self_pos (ne : u ≠ O) : 0 < projection u u := by
  have sq (m : Int) : 0 ≤ m*m := by
    by_cases z : m = 0
    · simp [z]
    · exact Int.le_of_lt (positive_square z)
  unfold projection
  by_cases a : u.1 = 0
  · have b : u.2 ≠ 0 := fun h => ne (Prod.ext a h)
    have := positive_square b
    have := sq u.1
    omega
  · have := positive_square a
    have := sq u.2
    omega

private theorem side_bound {t a : Int} {B : Nat} (lo : -(B:Int) ≤ t) (hi : t ≤ B) :
    -((a.natAbs * B : Nat) : Int) ≤ a*t ∧ a*t ≤ ((a.natAbs * B : Nat) : Int) := by
  rw [Int.natCast_mul]
  by_cases h : 0 ≤ a
  · have l := Int.mul_le_mul_of_nonneg_left lo h
    have r := Int.mul_le_mul_of_nonneg_left hi h
    rw [Int.mul_neg] at l
    rw [show (a.natAbs:Int) = a by omega]
    omega
  · have l := Int.mul_le_mul_of_nonneg_left lo (show 0 ≤ -a by omega)
    have r := Int.mul_le_mul_of_nonneg_left hi (show 0 ≤ -a by omega)
    rw [Int.mul_neg,Int.neg_mul,Int.neg_mul] at l
    rw [Int.neg_mul,Int.neg_mul] at r
    rw [show (a.natAbs:Int) = -a by omega,Int.neg_mul]
    omega

/-- An allowed displacement can lose only a constant amount in any
coordinate nondecreasing along the forward ray. On the initial section
its two-sided displacement is bounded. -/
def rayError (u n : Site) (B : Nat) :=
  (determinant u n).natAbs * B + (projection n u).natAbs * radius (neg u)

theorem ray_bounds {c : Site} (ne : u ≠ O) (fwd : 0 ≤ projection n u)
    (parallel : projection (perp u) x = projection (perp u) c)
    (strip : Alt.HalfStrip B (neg u) (perp u) x z)
    (end' : projection (neg u) z ≤ projection (neg u) c) :
    projection n c - rayError u n B ≤ projection n z ∧
    (projection (neg u) c - radius (neg u) ≤ projection (neg u) z →
      projection n z ≤ projection n c + rayError u n B) := by
  have pos := self_pos ne
  have id : projection u u * (projection n z - projection n c) =
      projection n u * (projection u z - projection u c) +
      determinant u n * (projection (perp u) z - projection (perp u) c) := by
    simp only [projection,perp,determinant]; grind
  have a := strip.2.1
  have d := strip.2.2
  rw [parallel] at a d
  have bound := side_bound (a:=determinant u n) a d
  rw [projection_neg,projection_neg] at end'
  have move : 0 ≤ projection u z - projection u c := by omega
  have nonneg := Int.mul_nonneg fwd move
  unfold rayError
  rw [Int.natCast_add]
  constructor
  · by_cases less : projection n z < projection n c
    · have h := Int.mul_le_mul_of_nonneg_right (show 1 ≤ projection u u by omega)
          (show 0 ≤ projection n c - projection n z by omega)
      rw [Int.one_mul,show projection n c - projection n z = -(projection n z-projection n c)
        by omega,Int.mul_neg] at h
      omega
    · omega
  · intro close
    rw [projection_neg,projection_neg] at close
    have up := side_bound (a:=projection n u) (B:=radius (neg u))
      (t:=projection u z-projection u c) (by omega) (by omega)
    by_cases greater : projection n c < projection n z
    · have h := Int.mul_le_mul_of_nonneg_right (show 1 ≤ projection u u by omega)
          (show 0 ≤ projection n z - projection n c by omega)
      rw [Int.one_mul] at h
      omega
    · omega

/-- Simultaneous period translates in a fixed integral direction. -/
theorem move_sc (per : Periodic P p q) (hx : P x) (u : Site) (k : Int) :
    P (shift x (sc (k*((p:Int)*q)) u)) := by
  have e : shift x (sc (k*((p:Int)*q)) u) =
      moveBy p q (k*q*u.1,k*p*u.2) x := by
    simp only [shift,sc,moveBy,Prod.ext_iff]
    grind
  rw [e]
  exact (per _ _).mpr hx

theorem directed_positive (det : determinant X Y ≠ 0) (ne : u ≠ O)
    (nx : 0 ≤ projection X u) (ny : 0 ≤ projection Y u) :
    0 < projection X u ∨ 0 < projection Y u := by
  by_cases a : 0 < projection X u
  · exact .inl a
  right
  apply Int.lt_of_not_ge
  intro h
  have x0 : projection X u = 0 := by omega
  have y0 : projection Y u = 0 := by omega
  have l : determinant X Y * u.1 = Y.2 * projection X u - X.2 * projection Y u := by
    unfold projection determinant; grind
  have d : determinant X Y * u.2 = X.1 * projection Y u - Y.1 * projection X u := by
    unfold projection determinant; grind
  simp only [x0,y0,Int.mul_zero,Int.sub_zero] at l d
  exact ne (Prod.ext ((Int.mul_eq_zero.mp l).resolve_left det)
    ((Int.mul_eq_zero.mp d).resolve_left det))

theorem diagonal (det : determinant X Y ≠ 0) :
    ∃ w, projection X w = projection Y w ∧ 0 < projection X w := by
  let v : Site := (Y.2-X.2,X.1-Y.1)
  have a : projection X v = determinant X Y := by simp only [projection,v,determinant]; grind
  have d : projection Y v = determinant X Y := by simp only [projection,v,determinant]; grind
  exact ⟨sc (determinant X Y) v,by rw [projection_sc,projection_sc,a,d],
    by rw [projection_sc,a]; exact positive_square det⟩

/-- A fixed active residue can be placed within bounded error of the
diagonal of a translated corner, including in an oblique basis. -/
theorem translated_corner (det : determinant X Y ≠ 0) (hp : 0 < p) (hq : 0 < q)
    (active : ∃ x, P x) (per : Periodic P p q) (margin : Nat) :
    ∃ K : Nat, ∀ cut : Int, ∃ c, P c ∧
      cut + margin < projection X c ∧ projection X c + margin ≤ cut + K ∧
      cut + margin < projection Y c ∧ projection Y c + margin ≤ cut + K := by
  obtain ⟨a,ha⟩ := active
  obtain ⟨w,e,good⟩ := diagonal det
  let D := (p:Int)*q*projection X w
  have pos : 0 < D := Int.mul_pos (Int.mul_pos (by omega) (by omega)) good
  let U := (margin:Int) + (projection X a).natAbs + (projection Y a).natAbs
  refine ⟨(2*U+D).toNat,?_⟩
  intro cut
  let k := (cut+U)/D + 1
  have big : cut+U < k*D := (Int.ediv_lt_iff_lt_mul pos).mp (by unfold k; omega)
  have small : k*D ≤ cut+U+D := by
    have := (Int.le_ediv_iff_mul_le pos).mp (Int.le_refl ((cut+U)/D))
    unfold k
    rw [Int.add_mul,Int.one_mul]
    omega
  refine ⟨_,move_sc per ha w k,?_⟩
  rw [projection_shift,projection_shift,projection_sc,projection_sc,← e,
      Int.mul_assoc k]
  change cut + ↑margin < projection X a + k*D ∧ projection X a + k*D + ↑margin ≤ _ ∧
      cut + ↑margin < projection Y a + k*D ∧ projection Y a + k*D + ↑margin ≤ _
  unfold U at *
  omega

/-- Far sites in the active residue reached along the forward direction. -/
theorem forward_target (det : determinant X Y ≠ 0) (hp : 0 < p) (hq : 0 < q)
    (ne : u ≠ O) (nx : 0 ≤ projection X u) (ny : 0 ≤ projection Y u)
    (per : Periodic P p q) {c : Site} (base : P c) (L : Int) :
    ∃ z, P z ∧ projection (perp u) z = projection (perp u) c ∧
      projection (neg u) z ≤ projection (neg u) c ∧
      (L < projection X z ∨ L < projection Y z) ∧ (0 < projection Y u → L < projection Y z) := by
  let k := (L - projection X c).natAbs + (L - projection Y c).natAbs + 1
  let m := (k : Int) * ((p:Int)*q)
  have period : 0 < (p:Int)*q := Int.mul_pos (by omega) (by omega)
  have large : (k : Int) ≤ m := by
    have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ (p:Int)*q by omega)
      (show 0 ≤ (k:Int) by omega)
    simpa only [Int.mul_one,m]
  have rise (n : Site) (hn : 0 < projection n u) :
      (k:Int) ≤ m * projection n u := by
    have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ projection n u by omega)
        (show 0 ≤ m by omega)
    rw [Int.mul_one] at this
    omega
  refine ⟨_,move_sc per base u k,?_⟩
  change projection (perp u) (shift c (sc m u)) = projection (perp u) c ∧
      projection (neg u) (shift c (sc m u)) ≤ projection (neg u) c ∧
      (L < projection X (shift c (sc m u)) ∨ L < projection Y (shift c (sc m u))) ∧
      (0 < projection Y u → L < projection Y (shift c (sc m u)))
  simp only [projection_shift,projection_sc,projection_perp,Int.mul_zero,Int.add_zero,
    projection_neg,Int.mul_neg]
  have := Int.mul_nonneg (show 0 ≤ m by omega) (Int.le_of_lt (self_pos ne))
  have a : 0 < projection X u → L < projection X c + m * projection X u :=
    fun h => by have := rise X h; unfold k at *; omega
  have d : 0 < projection Y u → L < projection Y c + m * projection Y u :=
    fun h => by have := rise Y h; unfold k at *; omega
  have f := (directed_positive det ne nx ny).imp a d
  constructor
  · trivial
  exact ⟨by omega,f,d⟩

end Arena.Point
