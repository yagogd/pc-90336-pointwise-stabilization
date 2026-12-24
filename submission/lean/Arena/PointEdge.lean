import Arena.PointWing
import Arena.TiltBand

/-!
Comparison of the initial sector maximum with the two boundary rays.
Only bounded tubes around these rays are needed, and both steps in the
regular lattice may be arbitrary positive integers.
-/
namespace Arena.Point

open Arena.Slope

variable {b : Field} {f : Face} {D R B r : Nat} {hi : Bool}
    {x y X Y v : Site} {z j M : Int} {h g : Signed}

def NearRay (f : Face) (B : Nat) (x : Site) : Prop :=
  ∃ j : Int, 0 ≤ j ∧ radius (vec (times j f.T) x) ≤ B

def RayBound (f : Face) (h : Signed) (M : Int) : Prop :=
  ∀ j : Int, 0 ≤ j → h (times j f.T) - f.m*j ≤ M

theorem NearRay.increase {L : Nat} (a : NearRay f B x) (le : B ≤ L) : NearRay f L x := by
  obtain ⟨j,hj,b⟩ := a
  exact ⟨j,hj,Nat.le_trans b le⟩

theorem near_boundary (f : Face) (det : determinant X Y ≠ 0)
    (pos : 0 < dot X f.T) (zero : dot Y f.T = 0) (r : Nat) :
    ∃ B, ∀ x, 0 ≤ dot X x → 0 ≤ dot Y x → dot Y x ≤ (r:Int) → NearRay f B x := by
  let L := r + (dot X f.T).natAbs
  refine ⟨(radius X+radius Y)*L,?_⟩
  intro x nx ny edge
  let j := dot X x / dot X f.T
  have hj : 0 ≤ j := Int.ediv_nonneg nx (Int.le_of_lt pos)
  refine ⟨j,hj,NearBox.radius_bound det ?_⟩
  change (dot X (vec (times j f.T) x)).natAbs ≤ L ∧
    (dot Y (vec (times j f.T) x)).natAbs ≤ L
  rw [dot_vec,dot_vec,dot_times,dot_times,zero,Int.mul_zero,Int.mul_comm j]
  have e := Int.emod_add_mul_ediv (dot X x) (dot X f.T)
  have := Int.emod_lt_of_pos (dot X x) pos
  have := Int.emod_nonneg (dot X x) (Int.ne_of_gt pos)
  unfold L j
  omega

theorem Wing.origin (w : Wing b D R f hi) : w.zone 0 O := by
  unfold zone FanZone
  split <;> simp [Cone,Side,O,projection]

theorem Wing.edge (w : Wing b D R f hi) (r : Nat) :
    ∃ B, ∀ x, w.zone 0 x → ¬ w.zone r x → NearRay f B x ∨ NearRay w.other B x := by
  obtain ⟨K,first⟩ := near_boundary f w.det w.tangent w.across r
  by_cases side : w.straight = true
  · have other : w.other.T = neg f.T := by simpa only [ite_eq_left side] using w.second
    have pos : 0 < dot (neg w.X) w.other.T := by
      rw [other]
      simpa only [dot,neg,Int.neg_mul_neg] using w.tangent
    have zero : dot w.Y w.other.T = 0 := by
      rw [other]
      have := w.across
      simp only [dot,neg,Int.mul_neg] at *
      omega
    obtain ⟨L,second⟩ := near_boundary w.other (neg_swap w.det) pos zero r
    refine ⟨K+L,?_⟩
    intro x here out
    simp only [zone,FanZone,ite_eq_left side,Side,Int.natCast_zero] at here out
    have edge : projection w.Y x ≤ r := by omega
    by_cases forward : 0 ≤ dot w.X x
    · exact .inl ((first x forward here edge).increase (Nat.le_add_right ..))
    · have h : 0 ≤ dot (neg w.X) x := by
        change 0 ≤ projection (neg w.X) x
        rw [projection_neg]
        change ¬ 0 ≤ projection w.X x at forward
        omega
      exact .inr ((second x h here edge).increase (Nat.le_add_left ..))
  · have other : 0 < dot w.Y w.other.T ∧ dot w.X w.other.T = 0 := by
      simpa only [ite_eq_right side] using w.second
    obtain ⟨L,second⟩ := near_boundary w.other (det_swap w.det) other.1 other.2 r
    refine ⟨K+L,?_⟩
    intro x here out
    simp only [zone,FanZone,ite_eq_right side,Cone,Int.natCast_zero] at here out
    by_cases forward : (r:Int) ≤ projection w.X x
    · have e : projection w.Y x ≤ r := by omega
      exact .inl ((first x here.1 here.2 e).increase (Nat.le_add_right ..))
    · have e : projection w.X x ≤ r := by omega
      exact .inr ((second x here.2 here.1 e).increase (Nat.le_add_left ..))

theorem ray_value (f : Face) (aff : Affine f.p f.q v g)
    (along : dot v f.t = f.m) (j : Int) : g (times j f.T) = g O + f.m*j := by
  have e : times j f.T = lattice f.p f.q (times j f.t) := by
    simp only [times,Alt.Face.T,lattice,Int.mul_assoc]
  rw [e,aff.at_lattice,dot_times,along,Int.mul_comm j]

theorem RayBound.near {G : Nat} (bound : RayBound f h M)
    (aff : Affine f.p f.q v g) (along : dot v f.t = f.m)
    (hs : SlopeBound h D) (gs : SlopeBound g G) (a : NearRay f B x) :
    h x-g x ≤ M + (g O).natAbs + ↑(D*B) + ↑(G*B) := by
  obtain ⟨j,hj,d⟩ := a
  have d' : radius (vec x (times j f.T)) ≤ B := by
    unfold radius vec at d ⊢
    omega
  have := bound j hj
  have := hs.close (times j f.T) x
  have := gs.close x (times j f.T)
  have := Nat.mul_le_mul_left D d
  have := Nat.mul_le_mul_left G d'
  have := ray_value f aff along j
  omega

theorem Wing.ceiling (w : Wing b D R f hi) :
    ∃ K : Nat, ∀ h M, Held b h → SlopeBound h D → RayBound f h M →
      RayBound w.other h M → Ceiling w.zone w.g h 0 (M+K) := by
  obtain ⟨C,A,_,_,dec⟩ := w.decay
  obtain ⟨B,edge⟩ := w.edge C
  obtain ⟨G,gs⟩ := w.aff.slope_bound f.hp f.hq
  obtain ⟨L,lower⟩ := w.lower
  refine ⟨A+(w.g O).natAbs+D*B+G*B,?_⟩
  intro h M held slope left right
  have mpos : 0 ≤ M := by
    have e := left 0 (Int.le_refl _)
    simpa only [times_zero,held.2,Int.mul_zero,Int.sub_zero] using e
  obtain ⟨U,hu⟩ := held.1.2
  obtain ⟨z,hz,best⟩ := intMax (w.zone 0) (fun y => h y-w.g y) O w.origin (U+L)
    (fun y hy => by have := hu y; have := lower y hy; omega)
  intro x hx
  have := best x hx
  by_cases deep : w.zone C z
  · have top : Ceiling w.zone w.g h 0 (h z-w.g z) := best
    have e := dec h held slope 0 _ top z (by rw [Nat.zero_add]; exact deep)
    simp only [Nat.zero_add,Nat.mul_one] at e
    omega
  · rcases edge _ hz deep with a|d
    · have := left.near w.aff w.along slope gs a
      omega
    · have other : Affine w.other.p w.other.q w.v w.g := by rw [w.xp,w.yq]; exact w.aff
      have := right.near other w.along' slope gs d
      omega

end Arena.Point
