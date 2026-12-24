import Arena.PointFillOffers

/-!
Parallel walls for disjoint recurrent phases, and control of the transverse
coordinate along a single lifted component. Orientations are measured by
the actual physical displacement vectors.
-/
namespace Arena.Point

open Arena.Slope

variable {b c : Field} {P Q : Site → Prop} {p q : Nat} {n m x y z u X Y v : Site}

def ThinBoth (P : Site → Prop) (n : Site) : Prop :=
  Narrow P n ∧ Narrow (fun x => ¬ P x) n

theorem parallel_walls (hp : 0 < p) (hq : 0 < q)
    (perP : Periodic P p q) (perQ : Periodic Q p q)
    (apart : ∀ x, P x → Q x → False) (wp : Winds P p q) (wq : Winds Q p q) :
    ∃ n, n ≠ O ∧ ThinBoth P n ∧ ThinBoth Q n := by
  obtain ⟨i,ni,a⟩ := wp
  obtain ⟨j,nj,d⟩ := wq
  have par := loop_parallel hp hq perP apart a d
  have rev : determinant j i = 0 := by
    unfold determinant at *
    rw [Int.mul_comm j.1, Int.mul_comm j.2]
    omega
  have pOut : Narrow (fun x => ¬ P x) (normal p q i) := by
    apply narrow_of_loops hp hq
    intro k h
    rw [normal_det,loop_parallel hp hq perP (fun _ a b => b a) a h,Int.mul_zero]
  have qOut : Narrow (fun x => ¬ Q x) (normal p q i) := by
    apply narrow_of_loops hp hq
    intro k h
    have e := loop_parallel hp hq perQ (fun _ a b => b a) d h
    rw [normal_det,det_parallel nj rev e,Int.mul_zero]
  refine ⟨normal p q i,normal_ne hp hq ni,⟨?_,pOut⟩,⟨?_,qOut⟩⟩
  · obtain ⟨B,h⟩ := qOut
    exact ⟨B,fun x y path => h x y (path.mono (fun z hz => apart z hz))⟩
  · obtain ⟨B,h⟩ := pOut
    exact ⟨B,fun x y path => h x y (path.mono (fun z hz h' => apart z h' hz))⟩

theorem Polar.orthogonal (pol : Polar b u) (hb : Stable b) (support : Supported b P)
    (ne : m ≠ O) (thin : ThinBoth P m) : projection m u = 0 := by
  have a : ¬ 0 < projection m u :=
    fun e => pol m e (thin_front hb support ne thin.1 thin.2)
  have d : ¬ 0 < projection (neg m) u :=
    fun e => pol (neg m) e (thin_front hb support (neg_ne ne) thin.1.negate thin.2.negate)
  rw [projection_neg] at d
  omega

theorem perp_det (u m : Site) : determinant (perp u) m = -projection m u := by
  simp only [determinant,perp,projection]; grind

theorem orthogonal_det (nu : u ≠ O) (nm : m ≠ O) (orth : projection m u = 0) :
    determinant u m ≠ 0 := by
  intro bad
  have dp : determinant (perp m) m ≠ 0 := by
    rw [perp_det]
    have := self_pos nm
    omega
  have a : projection (perp m) u = 0 := by
    have e : projection (perp m) u = -determinant u m := by
      simp only [projection,determinant,perp]; grind
    rw [e,bad,Int.neg_zero]
  have := directed_positive dp nu (Int.le_of_eq a.symm) (Int.le_of_eq orth.symm)
  omega

/-- Two nonzero directions transverse to one and the same normal cannot
both lie on distinct boundary axes. -/
theorem one_transverse (det : determinant X Y ≠ 0) (nu : u ≠ O) (nv : v ≠ O)
    (nm : m ≠ O) (a : projection m u = 0) (d : projection m v = 0)
    (hu : 0 ≤ projection Y u) (hv : 0 ≤ projection X v) :
    0 < projection Y u ∨ 0 < projection X v := by
  apply Classical.byContradiction
  intro no
  have uy : projection Y u = 0 := by omega
  have vx : projection X v = 0 := by omega
  have i : determinant m Y = 0 := by
    apply Classical.byContradiction
    intro hi
    have := directed_positive hi nu (Int.le_of_eq a.symm) hu
    omega
  have j : determinant m X = 0 := by
    apply Classical.byContradiction
    intro hj
    have := directed_positive hj nv (Int.le_of_eq d.symm) hv
    omega
  exact det (det_parallel nm j i)

/-- Quantitative comparison of transverse coordinates. -/
theorem Narrow.component_bound (thin : Narrow P m) (nu : u ≠ O)
    (nm : m ≠ O) (orth : projection m u = 0) (a : Site) :
    ∃ B : Nat, ∀ x, Reach P a x → (projection (perp u) x).natAbs ≤ B := by
  obtain ⟨D,h⟩ := thin
  have nz := orthogonal_det nu nm orth
  let R := (projection m a).natAbs + D
  refine ⟨(projection u u).natAbs * R,?_⟩
  intro x path
  have mx : (projection m x).natAbs ≤ R := by
    have := h _ _ path
    have := h _ _ path.symm
    unfold R
    omega
  have identity : determinant u m * projection (perp u) x =
      projection u u * projection m x := by
    have e : determinant u m * projection (perp u) x =
        projection u u * projection m x - projection m u * projection u x := by
      simp only [projection,determinant,perp]
      grind
    rw [e,orth,Int.zero_mul,Int.sub_zero]
  have cmp := congrArg Int.natAbs identity
  rw [Int.natAbs_mul,Int.natAbs_mul] at cmp
  have big := Nat.mul_le_mul_right (projection (perp u) x).natAbs
      (show 1 ≤ (determinant u m).natAbs by omega)
  rw [Nat.one_mul,cmp] at big
  exact Nat.le_trans big (Nat.mul_le_mul_left _ mx)

theorem tilted_floor (S : Site) (pos : 0 < projection S u)
    (forward : 0 ≤ projection X u) (B : Nat) (r : Int) :
    ∃ l : Int, ∀ x, (projection (perp u) x).natAbs ≤ B →
      r ≤ projection S x → l ≤ projection X x := by
  let L : Int := projection X u * r - ((determinant S X).natAbs * B : Nat)
  refine ⟨min 0 L,?_⟩
  intro x bounded low
  have e : projection S u * projection X x = projection X u * projection S x +
      determinant S X * projection (perp u) x := by
    simp only [projection,determinant,perp]
    grind
  have g : (determinant S X * projection (perp u) x).natAbs ≤ (determinant S X).natAbs * B :=
    by rw [Int.natAbs_mul]; exact Nat.mul_le_mul_left _ bounded
  have := Int.mul_le_mul_of_nonneg_left low forward
  by_cases a : projection X x < 0
  · have cmp := Int.mul_le_mul_of_nonneg_right (show 1 ≤ projection S u by omega)
        (show 0 ≤ -projection X x by omega)
    rw [Int.one_mul,Int.mul_neg] at cmp
    unfold L
    omega
  · omega

def FiniteSlice (P : Site → Prop) (Y : Site) : Prop :=
  ∀ r : Int, ∃ B : Nat, ∀ x, P x → r ≤ projection Y x → radius x ≤ B

theorem slice_offer (per : Axial b p q) (hp : 0 < p) (hq : 0 < q)
    (root : P z) (quota : ∀ x, P x → Quota b P x)
    (finite : FiniteSlice P Y) (X : Site) (dual : Bool) : ReverseOffer b p q X Y dual := by
  let L := projection Y z - armBudget p q Y
  let Q (x : Site) := P x ∧ L ≤ projection Y x
  obtain ⟨B,small⟩ := finite L
  have cap (n : Site) : Capped Q n := by
    obtain ⟨k,h⟩ := bound_list (fun x => (projection n x).toNat) (fortSquare B)
    refine ⟨k,?_⟩
    rintro x ⟨hx,hi⟩
    have := h _ (radius_mem (small x hx hi))
    omega
  obtain ⟨k,h⟩ := cap (neg X)
  have lo : Floored Q X :=
    ⟨-k,fun x hx => by have e := h _ hx; rw [projection_neg] at e; omega⟩
  have base : Q z := ⟨root,by unfold L; omega⟩
  apply reverse_offer per hp hq base (cap Y) lo (fun _ => cap X)
  intro x hx high
  apply (quota _ hx.1).mono
  intro y e hy
  exact ⟨hy,by have := projection_step Y e.symm; unfold L; omega⟩

end Arena.Point
