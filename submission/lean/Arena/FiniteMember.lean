import Arena.FiniteTemplate
import Arena.FiniteLinearSolve

/-! A rational member of a periodic template is one finite linear system.
Variables 0 and 1 are the period increments and variable 2 is an optional
auxiliary scalar. Every site in a fundamental domain has its own variable
from index 3 onwards. -/

namespace Arena.Finite

open Slope

variable {p q : Nat} {l m : Template} {v x : Site} {f : Signed}
  {d k : Int} {u : Nat → Int}

def index (q : Nat) (x : Site) : Nat := x.2.toNat + q*x.1.toNat + 3

def pack (q : Nat) (v : Site) (a : Int) (f : Signed) : Nat → Int
  | 0 => v.1
  | 1 => v.2
  | 2 => a
  | j+3 => f (((j/q : Nat) : Int),((j%q : Nat) : Int))

def speed (u : Nat → Int) : Site := (u 0,u 1)

def unpack (p q : Nat) (u : Nat → Int) : Signed :=
  phase p q (speed u) (fun x => u (index q x))

theorem unpack_affine (hp : 0 < p) (hq : 0 < q) (u : Nat → Int) :
    Affine p q (speed u) (unpack p q u) := affine_phase hp hq _ _

theorem pack_read (v : Site) (a : Int) (f : Signed) (hx : x ∈ residuesBox p q) :
    pack q v a f (index q x) = f x := by
  obtain ⟨i,hi,j,hj,rfl⟩ : ∃ i : Nat, i < p ∧ ∃ j : Nat, j < q ∧ (↑i,↑j) = x := by
    simpa only [residuesBox,List.mem_flatMap,List.mem_range,List.mem_map] using hx
  have hq : 0 < q := by omega
  simp only [index,Int.toNat_natCast,pack]
  congr 1
  apply Prod.ext
  · simp [Nat.add_mul_div_left _ _ hq,Nat.div_eq_of_lt hj]
  · simp [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hj]

theorem unpack_pack (hp : 0 < p) (hq : 0 < q) (ha : Affine p q v f) (a : Int) :
    unpack p q (pack q v a f) = f := by
  funext x
  simp only [unpack,phase,pack_read v a f (repOf_mem hp hq x)]
  exact (ha.expand hp hq x).symm

def dotForm (x : Site) : Linear.Form :=
  Linear.add (Linear.scale x.1 (Linear.var 0)) (Linear.scale x.2 (Linear.var 1))

def levelForm (p q : Nat) (x : Site) : Linear.Form :=
  Linear.add (Linear.var (index q (repOf p q x))) (dotForm (cell p q x))

def fitRows (p q : Nat) (l : Template) : Linear.System :=
  (edges p q).map fun r =>
    Linear.le (Linear.const (l r.1 r.2)) (Linear.sub (levelForm p q r.2) (levelForm p q r.1))

@[simp] theorem dotForm_val (x : Site) (d : Int) (u : Nat → Int) :
    Linear.val (dotForm x) d u = dot (speed u) x := by
  simp [dotForm,speed,dot,Int.mul_comm]

@[simp] theorem levelForm_val (p q : Nat) (x : Site) (d : Int) (u : Nat → Int) :
    Linear.val (levelForm p q x) d u = unpack p q u x := by
  simp [levelForm,unpack,phase]

theorem fitRows_iff (hp : 0 < p) (hq : 0 < q) (hl : TPeriodic p q l) (d : Int)
    (u : Nat → Int) : (∀ r ∈ fitRows p q l, Linear.Holds r d u) ↔ Fits l d (unpack p q u) := by
  rw [← fits_edges hp hq hl (unpack_affine hp hq u)]
  simp only [fitRows,List.forall_mem_map,Linear.holds_le,Linear.val_const,Linear.val_sub,
    levelForm_val,Int.mul_comm d]

def memberTest (p q : Nat) (l : Template) (s : Linear.System) : Bool :=
  Linear.solve (s ++ fitRows p q l)

def Encodes (s : Linear.System) (A : Int → Site → Int → Prop) : Prop :=
  ∀ d u, (∀ r ∈ s, Linear.Holds r d u) ↔ A d (speed u) (u 2)

theorem memberTest_iff {s : Linear.System} {A : Int → Site → Int → Prop}
    (hp : 0 < p) (hq : 0 < q) (hl : TPeriodic p q l) (spec : Encodes s A) :
    memberTest p q l s = true ↔ ∃ d v a, 0 < d ∧ A d v a ∧ Member p q l v d := by
  rw [memberTest,Linear.solve_iff]
  unfold Encodes at spec
  simp only [Linear.Feasible,Linear.holds_append,fitRows_iff hp hq hl,spec]
  constructor
  · rintro ⟨d,hd,u,hA,fit⟩
    exact ⟨d,speed u,u 2,hd,hA,_,unpack_affine hp hq u,fit⟩
  · rintro ⟨d,v,a,hd,hA,f,ha,fit⟩
    refine ⟨d,hd,pack q v a f,hA,?_⟩
    rwa [unpack_pack hp hq ha]

def fixedSpeed (v : Site) : Linear.System :=
  Linear.eq (Linear.var 0) (Linear.const v.1) ++
  Linear.eq (Linear.var 1) (Linear.const v.2)

theorem fixedSpeed_spec (v : Site) :
    Encodes (fixedSpeed v) (fun d w _ => w = times d v) := by
  intro d u
  rw [fixedSpeed,Linear.holds_append,Linear.holds_eq,Linear.holds_eq]
  simp [speed,times,Int.mul_comm]

def joint (k : Int) (l m : Template) : Template :=
  fun x y => max (k*l x y) (k*m x y)

theorem joint_periodic (hl : TPeriodic p q l) (hm : TPeriodic p q m) (k : Int) :
    TPeriodic p q (joint k l m) := by
  intro x y i e
  simp only [joint,hl _ _ i e,hm _ _ i e]

theorem joint_fits (k : Int) (hd : 0 < d) :
    Fits (joint k l m) d f ↔ Fits l (d*k) f ∧ Fits m (d*k) f := by
  constructor
  · intro fit
    constructor
    · intro x y e
      rw [Int.mul_assoc]
      exact Int.le_trans (Int.mul_le_mul_of_nonneg_left (Int.le_max_left _ _)
        (Int.le_of_lt hd)) (fit x y e)
    · intro x y e
      rw [Int.mul_assoc]
      exact Int.le_trans (Int.mul_le_mul_of_nonneg_left (Int.le_max_right _ _)
        (Int.le_of_lt hd)) (fit x y e)
  · rintro ⟨a,b⟩ x y e
    unfold joint
    have := a x y e
    have := b x y e
    rcases (show max (k*l x y) (k*m x y) = k*l x y ∨ max (k*l x y) (k*m x y) = k*m x y by omega) with q|q <;>
      rw [q,← Int.mul_assoc] <;> assumption

def commonTest (p q : Nat) (v : Site) (k : Int) (l m : Template) : Bool :=
  memberTest p q (joint k l m) (fixedSpeed v)

/-- The same integer field fits both templates. A rational witness from
the linear solver can be rounded down simultaneously on every edge. -/
theorem commonTest_iff (hp : 0 < p) (hq : 0 < q) (hl : TPeriodic p q l)
    (hm : TPeriodic p q m) (v : Site) (k : Int) :
    commonTest p q v k l m = true ↔ ∃ f, Affine p q v f ∧ Fits l k f ∧ Fits m k f := by
  rw [commonTest,memberTest_iff hp hq (joint_periodic hl hm k) (fixedSpeed_spec v)]
  constructor
  · rintro ⟨d,w,_,hd,rfl,mem⟩
    obtain ⟨f,ha,hf⟩ := mem.floor hd
    rw [joint_fits _ (by decide : (0:Int) < 1),Int.one_mul] at hf
    exact ⟨f,ha,hf⟩
  · rintro ⟨f,ha,fl,fm⟩
    refine ⟨1,v,0,by decide,by simp,f,ha,?_⟩
    rwa [joint_fits _ (by decide : (0:Int) < 1),Int.one_mul,and_iff_right fl]

end Arena.Finite
