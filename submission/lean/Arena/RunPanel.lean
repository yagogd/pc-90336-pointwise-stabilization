import Arena.RunPanelSteps
import Arena.RunPanelBudget
import Arena.RunShape

/-! Executable panel verification. The dimensions are checked before
compiling the integer formulas. A zero period is totalized exactly as
in the specification, and both equality theorems are unconditional. -/
namespace Arena.Runtime

open Arena.Finite Arena.Pinned Arena.Point

namespace Panel

variable {H : Signed}

def plain (c : Field) (p q : Nat) (hh : Height H) (N : Nat)
    (e : Pinned.Panel) (hf : Height e.f) (M L : Int) (R : Nat) (w : PlainWitness) :
    Decidable (PanelVerify.plain c p q H N e M L R w) := by
  unfold PanelVerify.plain
  dsimp only
  refine conj (way c p q e.f e.X e.Y w.1 (coercive e.X e.Y hf)) fun _ => ?_
  refine conj (way c p q e.f e.Y e.X w.2.1 (coercive e.Y e.X hf)) fun _ => ?_
  refine conj (box hh hf e.m e.X e.Y M) fun _ => ?_
  refine conj (crossStep hh hf e.m e.X e.Y e.i (M+radius e.Y+1) L w.2.2) fun _ => ?_
  infer_instance

def wall (b c : Field) (p q : Nat) (hh : Height H) (N : Nat)
    (e : Pinned.Panel) (hf : Height e.f) (M L : Int) (R : Nat) (w : WallWitness) :
    Decidable (PanelVerify.wall b c p q H N e M L R w) := by
  unfold PanelVerify.wall
  dsimp only
  refine conj inferInstance fun _ => ?_
  refine conj inferInstance fun _ => ?_
  refine conj inferInstance fun _ => ?_
  refine conj (coercive e.X e.Y hf e.X) fun _ => ?_
  refine conj (jump b p q e.v e.X e.Y w.2.1.1 w.2.2) fun _ => ?_
  refine conj (drainStep hh hf e.m e.X e.Y M w.2.1.2.1) fun _ => ?_
  refine conj (spillStep hh hf e.m e.X e.Y e.i (M+radius e.Y+1) L w.2.1.2.2) fun _ => ?_
  infer_instance

def branch (b c : Field) (p q : Nat) (hh : Height H) (N : Nat)
    (e : Pinned.Panel) (hf : Height e.f) (M L : Int) (R : Nat)
    (w : PlainWitness × WallWitness) :
    Decidable (PanelVerify.branch b c p q H N e M L R w) := by
  unfold PanelVerify.branch
  split
  · exact wall b c p q hh N e hf M L R w.2
  · exact plain c p q hh N e hf M L R w.1

def checks (b : Field) (p q : Nat) (xs : Table) (hh : Height H) (N : Nat)
    (e : Pinned.Panel) (hf : Height e.f) (w : PanelWitness) :
    Decidable (PanelVerify.checks b p q xs H N e w) := by
  unfold PanelVerify.checks
  dsimp only
  let M := w.1.1
  let L := w.1.2.1
  let R := w.1.2.2.1
  let n := w.1.2.2.2
  refine conj inferInstance fun _ => ?_
  refine conj (inside hh hf (e.m+1) e.X e.Y e.i e.j) fun _ => ?_
  refine conj inferInstance fun _ => ?_
  refine conj inferInstance fun _ => ?_
  refine conj (pins xs e.X e.Y M) fun _ => ?_
  refine conj (agree hh hf e.m e.X e.Y R) fun _ => ?_
  refine conj inferInstance fun _ => ?_
  refine conj (crossStep hh hf e.m e.Y e.X e.j (M+radius e.X) L n) fun _ => ?_
  exact branch b (asField b e.f) p q hh N e hf M L R w.2

end Panel

def panelTest (b : Field) (p q : Nat) (xs : Table) (V : List Site)
    (k : Nat) (t : ShapeCode) (N : Nat) (u : PanelCode) (w : PanelWitness) : Bool :=
  @decide _ (Panel.guarded fun _ =>
    Panel.checks b p q xs (Place.current.shapeRead V k t) N
      (readPanel (p.pred+1) (q.pred+1) u)
      (readPanel_height (Nat.succ_pos p.pred) (Nat.succ_pos q.pred) u) w)

theorem panelTest_eq (b : Field) (p q : Nat) (xs : Table) (V : List Site)
    (k : Nat) (t : ShapeCode) (N : Nat) (u : PanelCode) (w : PanelWitness) :
    panelTest b p q xs V k t N u w = Finite.panelTest b p q xs V k t N u w := by
  apply Bool.eq_iff_iff.mpr
  simp only [panelTest,Finite.panelTest,decide_eq_true_eq]

def panelsTest (b : Field) (p q : Nat) (xs : Table) (V : List Site)
    (k : Nat) (t : ShapeCode) (N : Nat) (es : List PanelCode) (ws : List PanelWitness) : Bool :=
  coverTest es (panelTest b p q xs V k t N) ws

theorem panelsTest_eq (b : Field) (p q : Nat) (xs : Table) (V : List Site)
    (k : Nat) (t : ShapeCode) (N : Nat) (es : List PanelCode) (ws : List PanelWitness) :
    panelsTest b p q xs V k t N es ws = Finite.panelsTest b p q xs V k t N es ws := by
  have eq := funext (fun u => funext (panelTest_eq b p q xs V k t N u))
  rw [panelsTest,Finite.panelsTest,eq]

#print axioms panelTest_eq
#print axioms panelsTest_eq
end Arena.Runtime
