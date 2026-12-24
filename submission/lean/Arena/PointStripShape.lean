import Arena.PointStripTrim
import Arena.FiniteShapeClosure

/-!
The reference shape is the support of the two physical slope vectors.
On each deep half-plane the remainder is periodic by the plateau
formula. The general pinned chamber theorem handles the central band.
-/
namespace Arena.Point

open Arena.Slope

variable {b c a : Field} {p q k P Q D : Nat} {X Y z : Site} {xs : List (Site × Nat)}
    {H F g d : Signed} {m R L n K : Int} {T A U : Site → Prop} {V ns : List Site}

def stripSlopes (s : SideInfo b p q X Y H) (t : SideInfo b p q X (neg Y) H) :=
  [liftSlope p q s.v,liftSlope p q t.v]

theorem strip_support (s : SideInfo b p q X Y H) (t : SideInfo b p q X (neg Y) H) (x : Site) :
    (0 ≤ projection Y x → Finite.support (stripSlopes s t) x = projection (liftSlope p q s.v) x) ∧
    (projection Y x ≤ 0 → Finite.support (stripSlopes s t) x = projection (liftSlope p q t.v) x) := by
  have one : projection (liftSlope p q s.v) x = (s.a:Int)*projection Y x := s.gain x
  have two : projection (liftSlope p q t.v) x = (t.a:Int)*projection (neg Y) x := t.gain x
  simp only [stripSlopes,Finite.support,List.foldr_cons,List.foldr_nil,one,two,projection_neg]
  constructor
  · intro nonneg
    have := Int.mul_nonneg (Int.natCast_nonneg s.a) nonneg
    have := Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg t.a)
      (show -projection Y x ≤ 0 by omega)
    omega
  · intro nonpos
    have := Int.mul_nonneg (Int.natCast_nonneg t.a) (show 0 ≤ -projection Y x by omega)
    have := Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg s.a) nonpos
    omega

theorem SideInfo.correction (s : SideInfo b p q X Y H)
    (support : ∀ x, 0 ≤ projection Y x → Finite.support V x = projection (liftSlope p q s.v) x) :
    ∃ B : Nat, ∀ x, 0 ≤ projection Y x → (H x - Finite.plane V (p*q) x).natAbs ≤ B := by
  obtain ⟨A,hA⟩ := s.low
  obtain ⟨B,hB⟩ := s.high
  obtain ⟨C,hC⟩ := s.aff.error s.phase.hp s.phase.hq
  let k := p*q
  have hk : 0 < (k:Int) := by have : 0 < k := Nat.mul_pos s.phase.hp s.phase.hq; omega
  refine ⟨A+B+C+k,?_⟩
  intro x hx
  let u := Finite.support V x
  have near : ((k:Int)*s.F x - u).natAbs ≤ C := by
    unfold k u
    rw [support x hx,Int.natCast_mul]
    exact hC x
  have rem := Int.emod_add_mul_ediv u k
  have := Int.emod_lt_of_pos u hk
  have := Int.emod_nonneg u (Int.ne_of_gt hk)
  have short : ((k:Int)*(s.F x - u/k)).natAbs ≤ C+k := by
    rw [Int.mul_sub]
    omega
  rw [Int.natAbs_mul] at short
  have cmp := Nat.mul_le_mul_right (s.F x - u/k).natAbs (show 1 ≤ (k:Int).natAbs by omega)
  rw [Nat.one_mul] at cmp
  have := hA x
  have := hB x hx
  change (H x - u/k).natAbs ≤ _
  omega

theorem strip_shape (env : Finite.PinnedEnvelope b (Finite.sources xs) a H)
    (s : SideInfo b p q X Y H) (t : SideInfo b p q X (neg Y) H) (per : Axial b p q)
    (one : Plateau b Y s.F H m L) (two : Plateau b (neg Y) t.F H n K) :
    Finite.Shape (stripSlopes s t) (p*q) H := by
  obtain ⟨A,hA⟩ := s.correction (V:=stripSlopes s t) (fun x => (strip_support s t x).1)
  obtain ⟨C,hC⟩ := t.correction (V:=stripSlopes s t)
    (fun x hx => (strip_support s t x).2 (by rw [projection_neg] at hx; omega))
  let D := L.natAbs + K.natAbs
  have hp := s.phase.hp
  have hq := s.phase.hq
  have thin : Alt.ThinList [Y] := by
    intro w hw
    have : w = Y := by simpa using hw
    exact this ▸ det_nz (det_swap s.det)
  apply env.shape (C:=A+C) (B:=D) hp hq per (Nat.mul_pos hp hq) (Nat.mul_pos hp hq) thin
  · intro x y cong aligned
    rcases aligned Y List.mem_cons_self with ⟨px,py⟩|⟨px,py⟩
    · apply Finite.lift_chamber hp hq s.aff cong ((strip_support s t x).1 (by omega))
        ((strip_support s t y).1 (by omega))
      rw [one.same x (by unfold D at px; omega),one.same y (by unfold D at py; omega)]
      omega
    · apply Finite.lift_chamber hp hq t.aff cong ((strip_support s t x).2 (by omega))
        ((strip_support s t y).2 (by omega))
      rw [two.same x (by rw [projection_neg]; unfold D at px; omega),
        two.same y (by rw [projection_neg]; unfold D at py; omega)]
      omega
  · intro x
    by_cases nonneg : 0 ≤ projection Y x
    · exact Nat.le_trans (hA x nonneg) (Nat.le_add_right ..)
    exact Nat.le_trans (hC x (by rw [projection_neg]; omega)) (Nat.le_add_left ..)

end Arena.Point
