import Arena.FinitePanel
import Arena.FiniteEscape
import Arena.FinitePinsTest

/-! Explicit witness records for the two panel clauses. The phase field
is uniquely determined and is checked on a full rectangle, including
the lower bound on the signed residual. -/

namespace Arena.Finite.PanelVerify

open Pinned Point Slope

def jump (b : Field) (p q : Nat) (v X Y : Site) (d : Nat) (w : JumpWitness) : Prop :=
  let f := readQuad p q w.1
  let hi := w.2.1
  let n := w.2.2.1
  let D := w.2.2.2
  OnGrid p q f ∧ Point.Rim f hi v ∧ f.m = 0 ∧
  (if hi then 0 < f.hi else f.lo < 0) ∧ X = faceAxis f hi ∧ 0 < dot Y f.T ∧
  d = (projection X (times n f.S')).natAbs ∧
  f.jumpTest b D (times n f.S') (n*EndRate f hi) = true

def way (c : Field) (p q : Nat) (f : Signed) (X Y : Site) (B : Nat) : Prop :=
  stripAllTest c p q (neg X) Y B = true ∨
  (Coercive (Cone X Y) f X ∧ ¬offerTest c p q X Y true = true ∧
    (Coercive (Cone X Y) f Y ∨ ¬fullFrontTest c p q X = true)) ∨
  (Coercive (Cone X Y) f Y ∧ ¬fullFrontTest c p q Y = true ∧ ¬offerTest c p q X Y false = true)

def plain (c : Field) (p q : Nat) (H : Signed) (N : Nat)
    (e : Panel) (M L : Int) (R : Nat) (w : PlainWitness) : Prop :=
  let B := w.1
  let C := w.2.1
  let n := w.2.2
  way c p q e.f e.X e.Y B ∧ way c p q e.f e.Y e.X C ∧
    (∀ x, H x < e.f x + e.m → projection e.X x ≤ M ∧ projection e.Y x ≤ M) ∧
    CrossStep H e.f e.m e.X e.Y e.i (M+radius e.Y+1) L n ∧
    (R:Int) ≤ M ∧
    L + armBudget p q e.Y + armBudget p q e.X + radius e.Y + radius e.X + B + C ≤ N

def wall (b c : Field) (p q : Nat) (H : Signed) (N : Nat)
    (e : Panel) (M L : Int) (R : Nat) (w : WallWitness) : Prop :=
  let dx := w.1.1
  let dy := w.1.2
  let d := w.2.1.1
  let n := w.2.1.2.1
  let k := w.2.1.2.2
  (¬offerTest c p q e.X e.Y dx = true) ∧ (¬offerTest c p q e.Y e.X dy = true) ∧
    (dy = false → ¬fullFrontTest c p q e.X = true) ∧
    Coercive (Cone e.X e.Y) e.f e.X ∧ jump b p q e.v e.X e.Y d w.2.2 ∧
    DrainStep H e.f e.m e.X e.Y M n ∧
    SpillStep H e.f e.m e.X e.Y e.i (M+radius e.Y+1) L k ∧
    (R:Int)+d ≤ M ∧ L + armBudget p q e.Y + armBudget p q e.X ≤ N

def branch (b c : Field) (p q : Nat) (H : Signed) (N : Nat)
    (e : Panel) (M L : Int) (R : Nat) (w : PlainWitness × WallWitness) : Prop :=
  if e.wall then wall b c p q H N e M L R w.2 else plain c p q H N e M L R w.1

def checks (b : Field) (p q : Nat) (xs : Table) (H : Signed) (N : Nat)
    (e : Panel) (w : PanelWitness) : Prop :=
  let c := asField b e.f
  let M := w.1.1
  let L := w.1.2.1
  let R := w.1.2.2.1
  let n := w.1.2.2.2
  determinant e.X e.Y ≠ 0 ∧ Inside H e.f (e.m+1) e.X e.Y e.i e.j ∧
    exactCheck b p q e.f = true ∧ stableTest c p q = true ∧
    (∀ x ∈ sources xs, projection e.X x ≤ M ∧ projection e.Y x ≤ M) ∧
    (∀ x, Cone e.X e.Y R x → H x = e.f x + e.m) ∧
    M + radius e.X + radius e.Y + 1 ≤ L ∧
    CrossStep H e.f e.m e.Y e.X e.j (M+radius e.X) L n ∧
    branch b c p q H N e M L R w.2

variable {b c : Field} {p q B d N R : Nat} {X Y v : Site} {M L : Int}
  {f H : Signed} {e : Panel} {xs : Table}

theorem jump_iff : JumpProof b p q v X Y d ↔ ∃ w, jump b p q v X Y d w := by
  constructor
  · rintro ⟨r,h,n,D,ok⟩
    exact ⟨(r,h,n,D),ok⟩
  · rintro ⟨⟨r,h,n,D⟩,ok⟩
    exact ⟨r,h,n,D,ok⟩

theorem way_iff (hp : 0 < p) (hq : 0 < q) (per : Axial c p q) (st : Stable c)
    (det : determinant X Y ≠ 0) : way c p q f X Y B ↔ Way c p q f X Y B := by
  simp only [way,Way,stripAllTest_iff hp hq per (neg_swap det),offerTest_iff per hp hq,
    fullFrontTest_iff per st hp hq]

theorem plain_iff (hp : 0 < p) (hq : 0 < q) (per : Axial c p q) (st : Stable c)
    (det : determinant e.X e.Y ≠ 0) :
    PlainCheck c p q H N e M L R ↔ ∃ w, plain c p q H N e M L R w := by
  simp only [PlainCheck,plain,way_iff hp hq per st det,way_iff hp hq per st (det_swap det)]
  constructor
  · rintro ⟨B,C,n,ok⟩
    exact ⟨(B,C,n),ok⟩
  · rintro ⟨⟨B,C,n⟩,ok⟩
    exact ⟨B,C,n,ok⟩

theorem wall_iff (hp : 0 < p) (hq : 0 < q) (per : Axial c p q) (st : Stable c) :
    WallCheck b c p q H N e M L R ↔ ∃ w, wall b c p q H N e M L R w := by
  simp only [WallCheck,wall,jump_iff,offerTest_iff per hp hq,fullFrontTest_iff per st hp hq]
  constructor
  · rintro ⟨dx,dy,d,n,k,u,v,a,h,⟨w,j⟩,rest⟩
    exact ⟨((dx,dy),(d,n,k),w),u,v,a,h,j,rest⟩
  · rintro ⟨⟨⟨dx,dy⟩,⟨d,n,k⟩,w⟩,u,v,a,h,j,rest⟩
    exact ⟨dx,dy,d,n,k,u,v,a,h,⟨w,j⟩,rest⟩

theorem branch_iff (hp : 0 < p) (hq : 0 < q) (per : Axial c p q) (st : Stable c)
    (det : determinant e.X e.Y ≠ 0) :
    (if e.wall then WallCheck b c p q H N e M L R else PlainCheck c p q H N e M L R) ↔
      ∃ w, branch b c p q H N e M L R w := by
  unfold branch
  by_cases h : e.wall = true
  · simp only [ite_eq_left h,wall_iff hp hq per st]
    exact ⟨fun ⟨w,t⟩ => ⟨(default,w),t⟩,fun ⟨w,t⟩ => ⟨w.2,t⟩⟩
  · simp only [ite_eq_right h,plain_iff hp hq per st det]
    exact ⟨fun ⟨w,t⟩ => ⟨(w,default),t⟩,fun ⟨w,t⟩ => ⟨w.1,t⟩⟩

theorem checks_iff (hp : 0 < p) (hq : 0 < q) (per : Axial b p q) (af : Affine p q e.v e.f) :
    PanelCheck b p q xs H N e ↔ ∃ w, checks b p q xs H N e w := by
  have pc := asField_periodic per af
  constructor
  · rintro ⟨det,_,ins,c,M,L,R,n,phase,pins,cover,wide,cross,special⟩
    have eq : c = asField b e.f := by
      funext x
      simp only [asField,phase.residual,Int.toNat_natCast]
    subst c
    obtain ⟨w,ok⟩ := (branch_iff hp hq pc phase.stable det).mp special
    exact ⟨((M,L,R,n),w),det,ins,
      (exactCheck_iff per hp hq af).mpr (fun x => (phase.residual x).symm),
      (stableTest_iff hp hq pc).mpr phase.stable,pins,cover,wide,cross,ok⟩
  · rintro ⟨⟨⟨M,L,R,n⟩,w⟩,det,ins,ex,st,pins,cover,wide,cross,special⟩
    have stable := (stableTest_iff hp hq pc).mp st
    have residual := (exactCheck_iff per hp hq af).mp ex
    exact ⟨det,af,ins,asField b e.f,M,L,R,n,⟨hp,hq,stable,pc,fun x => (residual x).symm⟩,
      pins,cover,wide,cross,(branch_iff hp hq pc stable det).mpr ⟨w,special⟩⟩

end Arena.Finite.PanelVerify
