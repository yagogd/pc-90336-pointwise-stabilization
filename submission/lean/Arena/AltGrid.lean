import Arena.AltConfined
import Arena.AltStrip

/-! Interpreting a labelled finite game on the rectangular quotient.
The row type remains general so the same crossing lemma can be used
for active contacts with missing rows. -/
namespace Arena.Alt

inductive Dir where
  | east | west | north | south
deriving DecidableEq, Repr

def Dir.vec : Dir → Site
  | east => (1,0)
  | west => (-1,0)
  | north => (0,1)
  | south => (0,-1)

def Dir.act (e : Dir) (x : Site) := shift x e.vec

theorem Dir.adj (e : Dir) (x : Site) : Adj x (e.act x) := by
  cases e <;> simp [Adj,act,vec,shift,E,W,N,S,Int.sub_eq_add_neg]

abbrev Cell (p q : Nat) := {x : Site // x ∈ residuesBox p q}

variable {p q : Nat} {X Y : Site} (hp : 0 < p) (hq : 0 < q)

def cell (hp : 0 < p) (hq : 0 < q) (x : Site) : Cell p q :=
  ⟨repOf p q x,repOf_mem hp hq x⟩

theorem cell_move (x k : Site) :
    cell hp hq (moveBy p q k x) = cell hp hq x := by
  apply Subtype.ext
  simp only [cell,repOf,residue,moveBy,Int.add_mul_emod_self_right]

theorem cell_lift (x : Site) :
    moveBy p q (x.1 / p,x.2 / q) (cell hp hq x).val = x := by
  simp only [cell,repOf,moveBy,residue_expand _ hp,residue_expand _ hq]

theorem cell_rep (i : Cell p q) : cell hp hq i.val = i := by
  rcases i with ⟨x,hx⟩
  obtain ⟨u,hu,y⟩ := List.mem_flatMap.mp hx
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp y
  have lu := List.mem_range.mp hu
  have lv := List.mem_range.mp hv
  apply Subtype.ext
  simp only [cell,repOf,residue,Int.emod_eq_of_lt (by omega : 0 ≤ (u:Int)) (by omega : (u:Int) < p),
    Int.emod_eq_of_lt (by omega : 0 ≤ (v:Int)) (by omega : (v:Int) < q), Int.toNat_natCast]

theorem cell_next (x : Site) (e : Dir) :
    cell hp hq (e.act (cell hp hq x).val) = cell hp hq (e.act x) := by
  have eq : e.act x = moveBy p q (x.1 / p,x.2 / q) (e.act (cell hp hq x).val) := by
    conv => lhs; rw [← cell_lift hp hq x]
    unfold Dir.act moveBy shift
    apply Prod.ext <;> simp only <;> omega
  conv => rhs; rw [eq,cell_move]

structure Rows (p q : Nat) where
  ok : Cell p q → (Dir → Prop) → Prop
  mono : ∀ i s t, ok i s → (∀ e, s e → t e) → ok i t
  total : ∀ i, ok i (fun _ => True)

def Rows.game (rows : Rows p q) (hp : 0 < p) (hq : 0 < q) : Game (Cell p q) Dir where
  states := (residuesBox p q).attach
  edges := [.east,.west,.north,.south]
  state_mem := fun _ => List.mem_attach _ _
  edge_mem := by intro e; cases e <;> simp
  next := fun i e => cell hp hq (e.act i.val)
  good := rows.ok
  mono := rows.mono
  total := rows.total

def jump (X Y : Site) (_i : Cell p q) (e : Dir) : Site :=
  (projection X e.vec,projection Y e.vec)

def delta (X Y x y : Site) : Site :=
  (projection X y - projection X x, projection Y y - projection Y x)

theorem delta_same (X Y x : Site) : delta X Y x x = O := by simp [delta,O]

theorem delta_trans (X Y x y z : Site) :
    delta X Y x z = shift (delta X Y x y) (delta X Y y z) := by
  apply Prod.ext <;> simp only [delta,shift] <;> omega

theorem delta_step (X Y x : Site) (i : Cell p q) (e : Dir) :
    delta X Y x (e.act x) = jump X Y i e := by
  simp only [delta,Dir.act,projection_shift,jump]
  apply Prod.ext <;> simp only <;> omega

variable {hp : 0 < p} {hq : 0 < q} {rows : Rows p q} {i j : Cell p q} {w : Site} {n : Nat}

theorem lift_path {P : Cell p q → Prop}
    (path : (rows.game hp hq).Walk (jump X Y) (fun i _ => P i) i j n w)
    (endok : P j) {x : Site} (start : cell hp hq x = i) :
    ∃ z, Point.Reach (fun y => P (cell hp hq y)) x z ∧ cell hp hq z = j ∧
      delta X Y x z = w := by
  induction path generalizing x with
  | nil i => exact ⟨x,.base (start.symm ▸ endok),start,delta_same _ _ _⟩
  | @cons i j e n w hi _ ih =>
    have step : cell hp hq (e.act x) = (rows.game hp hq).next i e := by
      change _ = cell hp hq (e.act i.val)
      rw [← start,cell_next]
    obtain ⟨z,a,hj,move⟩ := ih endok step
    have here : P (cell hp hq x) := start.symm ▸ hi
    have first := (Point.Reach.base (P:=fun y => P (cell hp hq y)) (x:=x) here).step
      (e.adj x) a.start
    refine ⟨z,first.trans a,hj,?_⟩
    rw [delta_trans X Y x (e.act x) z,delta_step X Y x i e,move]

private theorem lift_loop {P : Cell p q → Prop}
    (path : (rows.game hp hq).Walk (jump X Y) (fun i _ => P i) i i n w) (hi : P i) :
    ∃ k, Point.Reach (fun y => P (cell hp hq y)) i.val (moveBy p q k i.val) ∧
      w = delta X Y i.val (moveBy p q k i.val) := by
  obtain ⟨z,a,hz,move⟩ := lift_path path hi (cell_rep hp hq i)
  have he := cell_lift hp hq z
  rw [hz] at he
  exact ⟨(z.1/p,z.2/q), by rw [he]; exact a, by rw [he]; exact move.symm⟩

private theorem det_pair (X Y a b : Site) :
    determinant (projection X a, projection Y a) (projection X b, projection Y b) =
      determinant X Y * determinant a b := by
  unfold determinant projection
  grind

private theorem det_lift {k l : Site} (h : determinant k l = 0) (X Y x y : Site) (p q : Nat) :
    determinant (delta X Y x (moveBy p q k x)) (delta X Y y (moveBy p q l y)) = 0 := by
  let a : Site := (k.1*p,k.2*q)
  let b : Site := (l.1*p,l.2*q)
  have ha : delta X Y x (moveBy p q k x) = (projection X a,projection Y a) := by
    change delta X Y x (shift x a) = _
    simp only [delta,projection_shift]; apply Prod.ext <;> simp only <;> omega
  have hb : delta X Y y (moveBy p q l y) = (projection X b,projection Y b) := by
    change delta X Y y (shift y b) = _
    simp only [delta,projection_shift]; apply Prod.ext <;> simp only <;> omega
  have eq : determinant a b = determinant k l * p * q := by
    simp only [determinant,a,b]
    grind
  rw [ha,hb,det_pair,eq,h]
  simp

/-- Only periodic crossing is used, including for degenerate labels. -/
theorem Rows.planar (rows : Rows p q) (hp : 0 < p) (hq : 0 < q) (X Y : Site) :
    (rows.game hp hq).Planar (jump X Y) := by
  intro P Q apart i j n m w v a b
  by_cases pi : P i
  · by_cases qj : Q j
    · obtain ⟨k,s,rfl⟩ := lift_loop a pi
      obtain ⟨l,t,rfl⟩ := lift_loop b qj
      have per : Point.Periodic (fun y => P (cell hp hq y)) p q := by
        intro x u
        simp only [cell_move]
      have h := Point.crossing hp hq per (fun _ => apart _) s t
      exact det_lift h _ _ _ _ _ _
    cases b with
    | nil => simp [O,determinant]
    | cons e h => exact False.elim (qj h)
  cases a with
  | nil => simp [O,determinant]
  | cons e h => exact False.elim (pi h)

end Arena.Alt
