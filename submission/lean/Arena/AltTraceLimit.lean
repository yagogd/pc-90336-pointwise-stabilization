import Arena.AltTracePrimitive

/-! Exact eventual values along a ray imply simultaneous agreement on
each transverse band. Both axes may be nonprimitive. -/
namespace Arena.Alt.Trace
open Arena.Point Arena.Slope

variable {h g : Signed} {d X Y x : Site} {B k : Nat}

def Along (h g : Signed) (d : Site) : Prop :=
  ∀ x, ∃ n : Nat, ∀ j : Nat, n ≤ j → h (shift x (times j d)) = g x

def OnBands (h g : Signed) (X Y : Site) : Prop :=
  ∀ B : Nat, ∃ T : Nat, ∀ x, (projection Y x).natAbs ≤ B →
    T ≤ projection X x → h x = g x

theorem Along.trace (a : Along h g d) : Slope.Trace h d g := by
  constructor
  · intro x
    obtain ⟨n,hn⟩ := a x
    exact ⟨n,fun j e => Int.le_of_eq (hn j e)⟩
  · intro x k
    obtain ⟨n,hn⟩ := a x
    exact ⟨n+k,by omega,hn _ (by omega)⟩

theorem Along.ball (a : Along h g d) (r : Nat) :
    ∃ n : Nat, ∀ k ≥ n, ∀ x, radius x ≤ r → h (shift x (times k d)) = g x :=
  finite_sync_ball (fun x k => h (shift x (times k d)) = g x) a r

theorem decompose (det : determinant X Y ≠ 0) (orth : projection Y d = 0)
    (pos : 0 < projection X d) (hx : (projection Y x).natAbs ≤ B)
    (large : k * (projection X d).natAbs ≤ projection X x) :
    ∃ y j, radius y ≤ (radius X + radius Y) * (B+(projection X d).natAbs) ∧
      k ≤ j ∧ x = shift y (times (j : Nat) d) := by
  let L := projection X d
  let i := projection X x / L
  let y := shift x (times (-i) d)
  have pl : 0 < L := pos
  have eq : projection X x = i * L + projection X x % L := by
    unfold i
    rw [Int.mul_comm,Int.add_comm,Int.emod_add_mul_ediv]
  have low := Int.emod_nonneg (projection X x) (Int.ne_of_gt pl)
  have top := Int.emod_lt_of_pos (projection X x) pl
  have le : (k : Int) ≤ i := by
    change (k:Int)*((L.natAbs:Int)) ≤ projection X x at large
    rw [show (L.natAbs:Int) = L by omega] at large
    apply Int.le_of_not_gt
    intro h
    have e := Int.mul_le_mul_of_nonneg_right (show i + 1 ≤ (k:Int) by omega)
      (Int.le_of_lt pl)
    rw [Int.add_mul,Int.one_mul] at e
    omega
  have near : NearBox X Y (B+(projection X d).natAbs) y := by
    have ex : projection X y = projection X x % L := by
      rw [show projection X y = _ from projection_shift X x _,
        show projection X (times (-i) d) = _ from projection_sc X _ _,Int.neg_mul]
      change projection X x + -(i*L) = _
      omega
    have ey : projection Y y = projection Y x := by
      rw [show projection Y y = _ from projection_shift Y x _,
        show projection Y (times (-i) d) = _ from projection_sc Y _ _,orth,Int.mul_zero,Int.add_zero]
    unfold NearBox
    rw [ex,ey]
    change (projection X x % L).natAbs ≤ B + L.natAbs ∧ _
    omega
  refine ⟨y,i.toNat,near.radius_bound det,by omega,?_⟩
  unfold y
  rw [Int.toNat_of_nonneg (show 0 ≤ i by omega),shift_assoc,← times_add,
    show -i+i=0 by omega,times_zero,shift_O]

theorem Along.bands (a : Along h g d) (det : determinant X Y ≠ 0)
    (orth : projection Y d = 0) (pos : 0 < projection X d) : OnBands h g X Y := by
  intro B
  obtain ⟨n,hn⟩ := a.ball ((radius X+radius Y)*(B+(projection X d).natAbs))
  refine ⟨n*(projection X d).natAbs,?_⟩
  intro x hx high
  obtain ⟨y,j,hy,le,rfl⟩ := decompose det orth pos hx (k:=n) (by omega)
  rw [hn _ le _ hy,a.trace.period.multiple]

theorem far (pos : 0 < projection X d) (x : Site) (T : Int) :
    ∃ N : Nat, ∀ i ≥ N, T ≤ projection X (shift x (times i d)) := by
  refine ⟨(T-projection X x).toNat,?_⟩
  intro i hi
  rw [projection_shift,show projection X (times (i : Nat) d) = _ from projection_sc X _ _]
  have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ projection X d by omega)
    (Int.natCast_nonneg i)
  omega

end Arena.Alt.Trace
