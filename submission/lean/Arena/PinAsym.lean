import Arena.PinArc
import Arena.TiltFront
import Arena.PointRelative

/-! Discrete upper and lower limits, with no choice of an effective
threshold. A fort occupying a half-plane can be translated past an
arbitrary prescribed cutoff. -/
namespace Arena.Pinned
open Arena.Slope Arena.Point

def Often (P : Site → Prop) (j : Site → Int) : Prop :=
  ∀ T : Int, ∃ x, P x ∧ T ≤ j x

def depth (X Y x : Site) := min (projection X x) (projection Y x)

variable {a b c : Field} {p q : Nat} {n X Y x : Site}
  {H g f : Signed} {P : Site → Prop} {j : Site → Int} {i m v : Int}

theorem often_max (freq : Often P j) (high : ∀ x, P x → g x ≤ m)
    (low : ∀ x, P x → i ≤ g x) :
    ∃ a : Int, Often (fun x => P x ∧ g x = a) j ∧
      ∃ R : Int, ∀ x, P x → R ≤ j x → g x ≤ a := by
  let L (a : Int) := Often (fun x => P x ∧ a ≤ g x) j
  have start : L i := by
    intro T; obtain ⟨x,hx,t⟩ := freq T
    exact ⟨x,⟨hx,low x hx⟩,t⟩
  have bounded (a : Int) (ha : L a) : a ≤ m := by
    obtain ⟨x,⟨hx,ax⟩,_⟩ := ha 0
    exact Int.le_trans ax (high x hx)
  obtain ⟨a,ha,top⟩ := intMax L id _ start m bounded
  have fail : ¬ L (a+1) := fun h => Int.not_le_of_gt (show a < a+1 by omega) (top _ h)
  obtain ⟨R,none⟩ := Classical.not_forall.mp fail
  have cut (x) (hx : P x) (r : R ≤ j x) : g x ≤ a :=
    Int.le_of_not_gt (fun e => none ⟨x,⟨hx,by omega⟩,r⟩)
  refine ⟨a,?_,R,cut⟩
  intro T
  obtain ⟨x,⟨hx,ax⟩,t⟩ := ha (max R T)
  exact ⟨x,⟨hx,Int.le_antisymm (cut x hx (by omega)) ax⟩,by omega⟩

theorem depth_exists (det : determinant X Y ≠ 0) (T : Int) : ∃ z, T ≤ depth X Y z := by
  obtain ⟨x,hx,ax⟩ := axis_dir det
  obtain ⟨y,hy,ay⟩ := axis_dir (det_swap det)
  let a := (T.natAbs:Int)+1
  refine ⟨times a (shift x y),?_⟩
  change T ≤ min (dot X (times a _)) (dot Y (times a _))
  change 0 < dot X x at hx
  change 0 < dot Y y at hy
  change dot X y = 0 at ay
  change dot Y x = 0 at ax
  rw [dot_times,dot_times,dot_shift,dot_shift,ay,ax,Int.zero_add,Int.add_zero]
  have x' := Int.mul_le_mul_of_nonneg_left (show 1 ≤ dot X x by omega) (show 0 ≤ a by unfold a; omega)
  have y' := Int.mul_le_mul_of_nonneg_left (show 1 ≤ dot Y y by omega) (show 0 ≤ a by unfold a; omega)
  rw [Int.mul_one] at x' y'
  unfold a at *
  omega

theorem deep_max (det : determinant X Y ≠ 0)
    (high : ∀ x, 0 ≤ depth X Y x → g x ≤ m) (low : ∀ x, i ≤ g x) :
    ∃ a : Int, Often (fun x => g x = a) (depth X Y) ∧
      ∃ R : Int, ∀ x, R ≤ depth X Y x → g x ≤ a := by
  have freq : Often (fun x => 0 ≤ depth X Y x) (depth X Y) := by
    intro T
    obtain ⟨x,hx⟩ := depth_exists det (max T 0)
    exact ⟨x,by omega,by omega⟩
  obtain ⟨a,ha,R,cut⟩ := often_max freq high (fun x _ => low x)
  refine ⟨a,?_,max R 0,fun x k => cut x (by omega) (by omega)⟩
  intro T
  obtain ⟨x,hx,h⟩ := ha T
  exact ⟨x,hx.2,h⟩

theorem far_site (X : Site) (R : Nat) (x : Site)
    (large : (radius X * R : Nat) < projection X x) : R < radius x := by
  apply Nat.lt_of_not_ge
  intro hx
  have h : (projection X x).natAbs ≤ radius X * R := dot_bound X x hx
  omega

theorem slide (phase : PhaseData b c p q f) (ne : X ≠ O) (ff : FullFront c X)
    (K : Int) : ∃ g : Signed, Good b g ∧ (∀ x, g x ≤ f x+1) ∧
      (∀ x, projection X x ≤ K → g x ≤ f x) ∧
      ∃ R : Int, ∀ x, R ≤ projection X x → g x = f x+1 := by
  obtain ⟨F,L,U,fort,lo,hi⟩ := ff
  obtain ⟨v,hv⟩ := unbounded_dot (full_ne phase.hp phase.hq ne) (K-L)
  let w := neg v
  have offset : projection X (disp p q w) < L-K := by
    change dot X (lattice p q (neg v)) < L-K
    rw [physical_as_index]
    have eq : dot (fullSlope p q X) (neg v) = -dot (fullSlope p q X) v := by
      simp only [dot,neg,Int.mul_neg]; omega
    omega
  let P (x : Site) := F (moveBy p q w x) = true
  let G (x : Site) := f x + 1 - (off P x : Int)
  have le (x) : f x ≤ G x := by unfold G off; split <;> omega
  refine ⟨G,?_,fun x => by unfold G; omega,?_,U - projection X (disp p q w),?_⟩
  · intro x
    by_cases h : P x
    · have a : Quota c P x := (quota_fort fort h).move phase.per
      have e := phase.residual x
      have z : off P x = 0 := by simp [off,h]
      unfold Quota incoming at a
      unfold At G
      unfold res at e
      omega
    · exact (phase.good x).lift (by simp [G,off,h]) (fun y _ => le y)
  · intro x hx
    have h : ¬ P x := by
      intro hx'
      have := lo _ hx'
      rw [projection_move] at this
      omega
    simp [G,off,h]
  · intro x hx
    have h : P x := hi _ (by rw [projection_move]; omega)
    simp [G,off,h]

end Arena.Pinned
