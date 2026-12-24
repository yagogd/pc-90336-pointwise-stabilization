import Arena.PointSector
import Arena.AltResult
import Arena.Regularization

/-!
Interface for the gluing argument along a ray. An endpoint may use a
pointed sector or a half-plane. The choice of orders of the two axes
of a pointed sector is local to this endpoint.
-/
namespace Arena.Point

open Arena.Slope

abbrev Face := Alt.Face

def Half (hi : Bool) (y : Int) : Prop := if hi then 0 ≤ y else y ≤ 0
def EndRate (f : Face) (hi : Bool) : Int := if hi then f.hi else f.lo

def FanZone (straight : Bool) (X Y : Site) : Zones :=
  if straight then Side Y else Cone X Y

structure Wing (b : Field) (D R : Nat) (f : Face) (hi : Bool) where
  other : Face
  v : Site
  g : Signed
  X : Site
  Y : Site
  straight : Bool
  aff : Affine f.p f.q v g
  along : dot v f.t = f.m
  rate : dot v f.s = EndRate f hi
  speed : ∀ x, dot (liftSlope f.p f.q v) x ≤ f.area * ↑(R * radius x)
  det : determinant X Y ≠ 0
  tangent : 0 < dot X f.T
  across : dot Y f.T = 0
  sign : if hi then 0 < dot Y f.S' else dot Y f.S' < 0
  xp : other.p = f.p
  yq : other.q = f.q
  along' : dot v other.t = other.m
  second : if straight then other.T = neg f.T else
    0 < dot Y other.T ∧ dot X other.T = 0
  lower : Lower (FanZone straight X Y) g
  decay : Decay b g (FanZone straight X Y) D

structure Entry (b : Field) (D R : Nat) where
  face : Face
  wing : ∀ hi, Wing b D R face hi
  per : Axial b face.p face.q
  rates : face.Rates b D
  no : ¬ face.ViolationD rates

variable {b : Field} {f : Face} {D R W : Nat} {hi : Bool} {x : Site} {z y : Int}

def Wing.zone (w : Wing b D R f hi) : Zones := FanZone w.straight w.X w.Y

def Covers (L : List (Entry b D R)) : Prop :=
  (∀ e ∈ L, ∀ hi, ∃ d ∈ L, d.face = (e.wing hi).other) ∧
  ∀ x, ∃ e ∈ L, ∃ hi, (e.wing hi).zone 0 x

theorem Wing.nested (w : Wing b D R f hi) : Nested w.zone := by
  unfold zone FanZone
  split
  · exact side_nested _
  · exact cone_nested _ _

theorem Wing.value (w : Wing b D R f hi) (z y : Int) :
    w.g (f.pt O z y) = w.g O + f.m*z + EndRate f hi*y := by
  have rep : repOf f.p f.q O = O := by simp [repOf,O,residue]
  rw [Alt.Face.pt,rep,w.aff,Alt.Face.idx,dot_shift,dot_times,dot_times,w.along,w.rate]
  rw [Int.mul_comm z,Int.mul_comm y,Int.add_assoc]

theorem Wing.weight (w : Wing b D R f hi) :
    ∃ B : Nat, ∀ x, w.g x ≤ ↑(R*radius x) + (B:Int) := by
  obtain ⟨B,hB⟩ := w.aff.error f.hp f.hq
  refine ⟨B,?_⟩
  intro x
  have e : (f.area*w.g x - dot (liftSlope f.p f.q w.v) x).natAbs ≤ B := hB x
  have := w.speed x
  by_cases enough : w.g x ≤ ↑(R*radius x)
  · omega
  · have cmp := Int.mul_le_mul_of_nonneg_right (show 1 ≤ f.area by have := f.area_pos; omega)
      (show 0 ≤ w.g x-↑(R*radius x) by omega)
    rw [Int.one_mul,Int.mul_sub] at cmp
    omega

theorem frame_eval (f : Face) (n : Site) (z y : Int) :
    dot n (f.pt O z y) = z * dot n f.T + y * dot n f.S' := by
  have e := f.point_step O z 0 y
  rw [Int.zero_add,f.point_zero] at e
  rw [e,dot_shift,dot_times,dot_times]

theorem EndRate.le (f : Face) (hi : Bool) (y : Int) :
    EndRate f hi*y ≤ max (f.lo*y) (f.hi*y) := by
  cases hi
  · exact Int.le_max_left ..
  · exact Int.le_max_right ..

theorem signed_high {k : Int} (e : Half hi y) (sign : if hi then 0 < k else k < 0) :
    (y.natAbs:Int) ≤ y*k := by
  cases hi
  · have neg : k < 0 := sign
    have low : y ≤ 0 := e
    have a := Int.mul_le_mul_of_nonneg_left (show 1 ≤ -k by omega) (show 0 ≤ -y by omega)
    rw [Int.mul_one,Int.neg_mul_neg] at a
    omega
  · have pos : 0 < k := sign
    have high : 0 ≤ y := e
    have a := Int.mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) high
    rw [Int.mul_one] at a
    omega

def Wing.margin (w : Wing b D R f hi) (W : Nat) :=
  W + W * (dot w.X f.S').natAbs

theorem Wing.enter (w : Wing b D R f hi) (side : Half hi y)
    (hy : y.natAbs ≤ W) (hz : (w.margin W:Int) ≤ z) :
    w.zone y.natAbs (f.pt O z y) := by
  have high : (y.natAbs:Int) ≤ dot w.Y (f.pt O z y) := by
    rw [frame_eval,w.across,Int.mul_zero,Int.zero_add]
    exact signed_high side w.sign
  have wide : (y.natAbs:Int) ≤ dot w.X (f.pt O z y) := by
    rw [frame_eval]
    have a := Int.mul_le_mul_of_nonneg_left (show 1 ≤ dot w.X f.T by
      have := w.tangent; omega) (show 0 ≤ z by omega)
    rw [Int.mul_one] at a
    have b : (y*dot w.X f.S').natAbs ≤ W*(dot w.X f.S').natAbs :=
      by rw [Int.natAbs_mul]; exact Nat.mul_le_mul_right _ hy
    unfold margin at hz
    omega
  unfold zone FanZone
  split
  · exact high
  · exact ⟨wide,high⟩

end Arena.Point
