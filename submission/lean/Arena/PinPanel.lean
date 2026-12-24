import Arena.PinPlain
import Arena.PointWallReady
import Arena.PointCodes

/-! The finite interface of a single sector. Neither a membership
oracle for true vertices nor a test of local realizability is included. -/
namespace Arena.Pinned
open Arena.Slope Arena.Point

structure Panel where
  X : Site
  Y : Site
  v : Site
  f : Signed
  m : Int
  i : Int
  j : Int
  wall : Bool

def Panel.pair (e : Panel) := (e.X,e.Y)

def JumpProof (b : Field) (p q : Nat) (v X Y : Site) (d : Nat) : Prop :=
  ∃ (c : Quad) (hi : Bool) (n : Int) (D : Nat),
  let f := readQuad p q c
  OnGrid p q f ∧ Point.Rim f hi v ∧ f.m = 0 ∧
  (if hi then 0 < f.hi else f.lo < 0) ∧ X = faceAxis f hi ∧ 0 < dot Y f.T ∧
  d = (projection X (times n f.S')).natAbs ∧
  f.jumpTest b D (times n f.S') (n*EndRate f hi) = true

def PlainCheck (c : Field) (p q : Nat) (H : Signed) (N : Nat)
    (e : Panel) (M L : Int) (R : Nat) : Prop :=
  ∃ B C n,
    Way c p q e.f e.X e.Y B ∧ Way c p q e.f e.Y e.X C ∧
    (∀ x, H x < e.f x + e.m → projection e.X x ≤ M ∧ projection e.Y x ≤ M) ∧
    CrossStep H e.f e.m e.X e.Y e.i (M+radius e.Y+1) L n ∧
    (R:Int) ≤ M ∧
    L + armBudget p q e.Y + armBudget p q e.X + radius e.Y + radius e.X + B + C ≤ N

def WallCheck (b c : Field) (p q : Nat) (H : Signed) (N : Nat)
    (e : Panel) (M L : Int) (R : Nat) : Prop :=
  ∃ dx dy d n k,
    (¬ReverseOffer c p q e.X e.Y dx) ∧ (¬ReverseOffer c p q e.Y e.X dy) ∧
    (dy = false → ¬FullFront c e.X) ∧
    Coercive (Cone e.X e.Y) e.f e.X ∧ JumpProof b p q e.v e.X e.Y d ∧
    DrainStep H e.f e.m e.X e.Y M n ∧
    SpillStep H e.f e.m e.X e.Y e.i (M+radius e.Y+1) L k ∧
    (R:Int)+d ≤ M ∧ L + armBudget p q e.Y + armBudget p q e.X ≤ N

def PanelCheck (b : Field) (p q : Nat) (xs : List (Site × Nat))
    (H : Signed) (N : Nat) (e : Panel) : Prop :=
  determinant e.X e.Y ≠ 0 ∧ Affine p q e.v e.f ∧
  Inside H e.f (e.m+1) e.X e.Y e.i e.j ∧
  ∃ (c : Field) (M L : Int) (R n : Nat),
    PhaseData b c p q e.f ∧
    (∀ x ∈ Finite.sources xs, projection e.X x ≤ M ∧ projection e.Y x ≤ M) ∧
    (∀ x, Cone e.X e.Y R x → H x = e.f x + e.m) ∧
    M + radius e.X + radius e.Y + 1 ≤ L ∧
    CrossStep H e.f e.m e.Y e.X e.j (M+radius e.X) L n ∧
    if e.wall then WallCheck b c p q H N e M L R else PlainCheck c p q H N e M L R

end Arena.Pinned
