import Arena.AltBands
import Arena.AltCeil
import Arena.AltCofinal

/-! Movement in a cylindrical coordinate and transport of local tests. -/
namespace Arena.Alt.Face
open Arena.Slope

variable (f : Face)

def tr (x : Site) (i : Int) := shift x (times i f.S')
def width := radius f.t
def slice (x : Site) := f.pt x 0 (f.Y x)

@[simp] theorem tr_zero (x : Site) : f.tr x 0 = x := by rw [tr,times_zero,shift_O]

theorem tr_tr (x : Site) (i j : Int) : f.tr (f.tr x i) j = f.tr x (i+j) := by
  rw [tr,tr,tr,shift_assoc,times_add]

theorem tr_shift (x z : Site) (i : Int) : f.tr (shift x z) i = shift (f.tr x i) z := by
  rw [tr,tr,shift_assoc,shift_comm z,←shift_assoc]

theorem tr_move (x : Site) (i : Int) :
    f.tr x i = moveBy f.p f.q (times i f.s) x := by
  simp only [tr,S',lattice,moveBy,times,shift,Int.mul_assoc]

theorem Y_tr (x : Site) (i : Int) : f.Y (f.tr x i) = f.Y x + i := by
  rw [tr_move,Y_affine,dot_times,indexY_s,Int.mul_one]

theorem Y_cyl : Cyl f.T f.Y := by
  intro x
  have := f.Y_affine x f.t
  rw [indexY_t,Int.add_zero] at this
  exact this

theorem tr_per {b : Field} (per : Axial b f.p f.q) (i : Int) :
    Period b (times i f.S') := period_multiple (per.period f.s.1 f.s.2) i

theorem slice_y (x : Site) : f.Y (f.slice x) = f.Y x := f.Y_pt _ _ _

theorem slice_radius {x : Site} {R : Nat} (hx : (f.Y x).natAbs ≤ R) :
    radius (f.slice x) ≤ f.reach 0 R := f.pt_radius x (by decide) hx

theorem slice_restore (x : Site) :
    shift (f.slice x) (times (f.Z x) f.T) = x := by
  rw [slice,←point_slide,Int.zero_add,point_decomp]

theorem slice_cyl (x : Site) : f.slice (shift x f.T) = f.slice x := by
  rw [slice,slice,Y_cyl]
  change f.pt (moveBy f.p f.q f.t x) _ _ = _
  rw [pt,rep_shift]; rfl

theorem slice_eq {h : Signed} (ch : Cyl f.T h) (x : Site) : h (f.slice x) = h x :=
  (f.cyl_decomp ch x).symm

theorem tr_cyl {h : Signed} (ch : Cyl f.T h) (i : Int) : Cyl f.T (fun x => h (f.tr x i)) := by
  intro x
  dsimp only
  rw [tr_shift,ch]

theorem tr_adj {x y : Site} (e : Adj x y) (i : Int) : Adj (f.tr x i) (f.tr y i) :=
  adj_shift e _

private theorem div_step (a : Int) {p : Nat} (hp : 0 < p) :
    (a+1)/p = a/p ∨ (a+1)/p = a/p+1 := by
  have pos : 0 < (p:Int) := by omega
  have h := Int.ediv_le_ediv pos (show a+1 ≤ a+1*(p:Int) by omega)
  rw [Int.add_mul_ediv_right _ _ (by omega)] at h
  have := Int.ediv_le_ediv pos (by omega : a ≤ a+1)
  omega

private theorem Y_east (x : Site) : (f.Y (E x) - f.Y x).natAbs ≤ f.width := by
  simp only [Y,determinant,Slope.cell,E,width,radius]
  rcases div_step x.1 f.hp with e|e <;> rw [e]
  · omega
  · rw [Int.mul_add,Int.mul_one]; omega

private theorem Y_north (x : Site) : (f.Y (N x) - f.Y x).natAbs ≤ f.width := by
  simp only [Y,determinant,Slope.cell,N,width,radius]
  rcases div_step x.2 f.hq with e|e <;> rw [e]
  · omega
  · rw [Int.mul_add,Int.mul_one]; omega

theorem Y_adj {x y : Site} (e : Adj x y) : (f.Y y - f.Y x).natAbs ≤ f.width := by
  rcases e with rfl|rfl|rfl|rfl
  · exact f.Y_east x
  · have := f.Y_east (W x)
    rw [show E (W x) = x by simp [E,W]] at this
    omega
  · exact f.Y_north x
  have := f.Y_north (S x)
  rw [show N (S x) = x by simp [N,S]] at this
  omega

theorem transport {b : Field} {u h : Signed} {x z : Site} {c : Int} (per : Period b z)
    (ok : At b h (shift x z)) (e : u x = h (shift x z)+c)
    (near : ∀ y, Adj x y → u y = h (shift y z)+c) : At b u x := by
  have h' : At b (fun y => h (shift y z)) x := by
    rw [At,per] at ok
    simpa only [At,E,W,N,S,shift,Int.sub_eq_add_neg,Int.add_assoc,
      Int.add_comm,Int.add_left_comm] using ok
  rw [At,e,near _ (.inl rfl),near _ (.inr (.inl rfl)),near _ (.inr (.inr (.inl rfl))),
    near _ (.inr (.inr (.inr rfl)))]
  unfold At at h'
  dsimp only at h'
  omega

theorem At_of_slice {b : Field} {h : Signed} (per : Axial b f.p f.q)
    (cyl : Cyl f.T h) {x : Site} (ok : At b h (f.slice x)) : At b h x := by
  have e : f.slice x = shift x (times (-f.Z x) f.T) := by
    conv => rhs; arg 1; rw [←f.slice_restore x]
    rw [shift_assoc,←times_add,show f.Z x + -f.Z x = 0 by omega,times_zero,shift_O]
  rw [e] at ok
  have hb : Period b f.T := per.period f.t.1 f.t.2
  exact transport (c:=0) (period_multiple hb _) ok
    (by rw [cyl.multiple,Int.add_zero]) (fun y _ => by rw [cyl.multiple,Int.add_zero])

theorem round_law {G : Signed} {k e : Int} (hk : 0 < k)
    (ag : Affine f.p f.q (times e f.indexY) G) (x : Site) (i : Int) :
    ceil k (G (f.tr x (i*k))) = ceil k (G x) + i*e := by
  rw [tr_move,ag,dot_times]
  have h : dot (times e f.indexY) f.s = e := by
    have d : dot (times e f.indexY) f.s = e*dot f.indexY f.s := by
      simp only [dot,times]; grind
    rw [d,indexY_s,Int.mul_one]
  rw [h,show i*k*e = k*(i*e) by grind,ceil_shift hk]

theorem round_cyl {G : Signed} {k e : Int}
    (ag : Affine f.p f.q (times e f.indexY) G) : Cyl f.T (fun x => ceil k (G x)) := by
  intro x
  have d : dot (times e f.indexY) f.t = e*dot f.indexY f.t := by
    simp only [dot,times]; grind
  have h := ag x f.t
  rw [d,indexY_t,Int.mul_zero,Int.add_zero] at h
  exact congrArg (ceil k) h

theorem bounded_diff {D R : Nat} {h : Signed} (sl : SlopeBound h D)
    {x : Site} (hx : radius x ≤ R) : (h x-h O).natAbs ≤ D*R := by
  have e : radius (vec x O) = radius x := by simp [vec,radius,O]
  have := sl.origin x
  have h' := sl.close x O
  rw [e] at h'
  have := Nat.mul_le_mul_left D hx
  omega

theorem table_signed (h : Signed) (a : Int) (L R : Nat)
    (bound : ∀ x, radius x ≤ R → (h x-a).natAbs ≤ L) :
    ∃ v ∈ labelTables (2*L) (fortSquare R), ∀ x, radius x ≤ R →
      (v x:Int) - L = h x-a := by
  obtain ⟨v,hv,eq⟩ := table_exists (fun x => (h x-a+L).toNat) (2*L) (fortSquare R)
  refine ⟨v,hv,?_⟩
  intro x hx
  have := bound x hx
  rw [eq x ((mem_fortSquare ..).mpr (by unfold radius at hx; omega))]
  omega

end Arena.Alt.Face
