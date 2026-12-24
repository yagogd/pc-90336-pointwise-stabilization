import Arena.TiltStrip
import Arena.FortSearch

/-! The two entries of a slope index are increments on the two generators
of the given rectangular lattice. An integer denominator, when needed, is
kept separately. -/
namespace Arena.Slope

def Affine (p q : Nat) (v : Site) (h : Signed) : Prop :=
  ∀ x i, h (moveBy p q i x) = h x + dot v i

def cell (p q : Nat) (x : Site) : Site := (x.1 / p,x.2 / q)
def lattice (p q : Nat) (i : Site) : Site := (i.1 * p,i.2 * q)
def liftSlope (p q : Nat) (v : Site) : Site := (v.1*q,v.2*p)
def fullSlope (p q : Nat) (a : Site) : Site := (a.1*p,a.2*q)
def phase (p q : Nat) (v : Site) (table : Signed) : Signed :=
  fun x => table (repOf p q x) + dot v (cell p q x)

def res (b : Field) (h : Signed) : Signed :=
  fun x => (b x : Int) + 4*h x - (h (E x) + h (W x) + h (N x) + h (S x))

def GoodSlope (b : Field) (p q : Nat) (v : Site) : Prop :=
  ∃ h, Affine p q v h ∧ Good b h

def Accessible (b : Field) (p q : Nat) (v : Site) : Prop :=
  ∃ h, Affine p q v h ∧ Local b h

variable {b : Field} {f g h : Signed} {p q : Nat} {v w i x y : Site}

theorem move_shift (p q : Nat) (i x : Site) :
    moveBy p q i x = shift x (lattice p q i) := rfl
@[simp] theorem move_zero (p q : Nat) (x : Site) : moveBy p q O x = x := by simp [moveBy,O]
@[simp] theorem move_origin (p q : Nat) (i : Site) : moveBy p q i O = lattice p q i := by
  simp [moveBy,O,lattice]
theorem move_sum (p q : Nat) (i j x : Site) :
    moveBy p q (shift i j) x = moveBy p q j (moveBy p q i x) := by
  simp only [moveBy,shift,Int.add_mul,Int.add_assoc]
theorem move_succ (p q : Nat) (i x : Site) :
    E (moveBy p q i x) = moveBy p q i (E x) ∧ W (moveBy p q i x) = moveBy p q i (W x) ∧
    N (moveBy p q i x) = moveBy p q i (N x) ∧ S (moveBy p q i x) = moveBy p q i (S x) := by
  simp [moveBy,E,W,N,S]; omega
theorem move_rep (hp : 0 < p) (hq : 0 < q) (x : Site) :
    moveBy p q (cell p q x) (repOf p q x) = x := by
  simp [moveBy,cell,repOf,residue_expand _ hp,residue_expand _ hq]
theorem rep_shift (p q : Nat) (x i : Site) : repOf p q (moveBy p q i x) = repOf p q x := by
  simp only [moveBy,repOf,residue,Int.add_mul_emod_self_right]
theorem cell_shift (hp : 0 < p) (hq : 0 < q) (x i : Site) :
    cell p q (moveBy p q i x) = shift (cell p q x) i := by
  apply Prod.ext <;> simp only [moveBy,cell,shift]
  · exact Int.add_mul_ediv_right _ _ (by omega)
  · exact Int.add_mul_ediv_right _ _ (by omega)
theorem rep_radius (hp : 0 < p) (hq : 0 < q) (x : Site) :
    radius (repOf p q x) ≤ p+q := by
  have := residue_lt x.1 hp; have := residue_lt x.2 hq
  simp only [radius,repOf]; omega

theorem affine_phase (hp : 0 < p) (hq : 0 < q) (v : Site) (u : Signed) :
    Affine p q v (phase p q v u) := by
  intro x i
  simp only [phase,rep_shift,cell_shift hp hq,dot_shift,Int.add_assoc]

theorem Affine.at_lattice (h : Affine p q v f) (i : Site) :
    f (lattice p q i) = f O + dot v i := by rw [← move_origin,h]

theorem Affine.expand (h : Affine p q v f) (hp : 0 < p) (hq : 0 < q) (x : Site) :
    f x = f (repOf p q x) + dot v (cell p q x) :=
  (congrArg f (move_rep hp hq x)).symm.trans (h _ _)

theorem Affine.read (h : Affine p q v f) (hp : 0 < p) (hq : 0 < q) :
    phase p q v f = f := funext (fun x => (h.expand hp hq x).symm)

theorem Affine.plus (h : Affine p q v f) (c : Int) : Affine p q v (fun x => f x + c) := by
  intro x i; dsimp only; rw [h]; omega

theorem Affine.join (hf : Affine p q v f) (hg : Affine p q v g) :
    Affine p q v (fun x => max (f x) (g x)) := by
  intro x i; dsimp only; rw [hf,hg]; omega

theorem Affine.scale (h : Affine p q v f) (k : Int) :
    Affine p q (times k v) (fun x => k*f x) := by
  intro x i; dsimp only; rw [h]; simp only [dot,times]; grind

theorem Affine.add (hf : Affine p q v f) (hg : Affine p q w g) :
    Affine p q (shift v w) (fun x => f x + g x) := by
  intro x i; dsimp only; rw [hf,hg]; simp only [dot,shift,Int.add_mul]; omega

theorem affine_dot (p q : Nat) (a : Site) :
    Affine p q (fullSlope p q a) (dot a) := by
  intro x i; simp only [moveBy,fullSlope,dot]; grind

theorem Affine.res (h : Affine p q v f) (per : Axial b p q) (x i : Site) :
    Slope.res b f (moveBy p q i x) = Slope.res b f x := by
  obtain ⟨e,w,n,s⟩ := move_succ p q i x
  have eq : b (moveBy p q i x) = b x := per x i.1 i.2
  simp only [Slope.res,eq,e,w,n,s,h _ _]; omega

theorem good_res_iff : Good b f ↔ ∀ x, res b f x ≤ 3 := by
  simp only [Good,At,res]
  exact forall_congr' (fun x => by omega)

theorem accessible_zero (hb : Stable b) (p q : Nat) : Accessible b p q O :=
  ⟨fun _ => 0,fun _ _ => by simp [dot,O],(Physical.zero hb).local⟩

theorem Accessible.good (h : Accessible b p q v) : GoodSlope b p q v := by
  obtain ⟨f,hf,hl⟩ := h
  exact ⟨f,hf,hl.good⟩

theorem lift_lattice (p q : Nat) (v i : Site) :
    dot (liftSlope p q v) (lattice p q i) = (p:Int)*q*dot v i := by
  simp only [dot,liftSlope,lattice]; grind

theorem Affine.correction (h : Affine p q v f) (hp : 0 < p) (hq : 0 < q) (x : Site) :
    (p:Int)*q*f x - dot (liftSlope p q v) x =
    (p:Int)*q*f (repOf p q x) - dot (liftSlope p q v) (repOf p q x) := by
  have e := congrArg (dot (liftSlope p q v)) (move_rep hp hq x)
  rw [move_shift,dot_shift,lift_lattice] at e
  rw [h.expand hp hq x, Int.mul_add]
  omega

theorem Affine.error (h : Affine p q v f) (hp : 0 < p) (hq : 0 < q) :
    ∃ B : Nat, ∀ x, ((p:Int)*q*f x - dot (liftSlope p q v) x).natAbs ≤ B := by
  obtain ⟨B,hB⟩ := finite_signed_bound (fun x => (p:Int)*q*f x - dot (liftSlope p q v) x) (p+q)
  refine ⟨B,fun x => ?_⟩
  rw [h.correction hp hq]
  exact hB _ (by have := rep_radius hp hq x; unfold radius at this; unfold Box; omega)

end Arena.Slope
