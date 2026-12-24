import Arena.AltTrap

/-! Integral coordinates on the original rectangular lattice in a
unimodular basis. The physical and cell coordinates differ by a bounded
error after multiplication by the period area. -/
namespace Arena.Alt.Face
open Arena.Slope

variable (f : Face)

def indexZ := turn f.s
def indexY : Site := (-f.t.2, f.t.1)
def area : Int := (f.p:Int)*f.q
def axisZ := liftSlope f.p f.q f.indexZ
def axisY := liftSlope f.p f.q f.indexY
def drive (σ : Int) := times (-σ) f.axisZ
def idx (z y : Int) := shift (times z f.t) (times y f.s)
def pt (r : Site) (z y : Int) := moveBy f.p f.q (f.idx z y) (repOf f.p f.q r)

theorem indexZ_t : dot f.indexZ f.t = 1 := by
  rw [← f.orientation]
  simp only [indexZ,turn,dot,determinant]
  grind

theorem indexZ_s : dot f.indexZ f.s = 0 := by
  simp only [indexZ,turn,dot]; grind

theorem indexY_t : dot f.indexY f.t = 0 := by
  simp only [indexY,dot]; grind

theorem indexY_s : dot f.indexY f.s = 1 := by
  rw [← f.orientation]
  simp only [indexY,dot,determinant]; grind

theorem Z_dot (x : Site) : f.Z x = dot f.indexZ (Slope.cell f.p f.q x) := by
  simp only [Z,indexZ,turn,dot,determinant]
  grind

theorem Y_dot (x : Site) : f.Y x = dot f.indexY (Slope.cell f.p f.q x) := by
  simp only [Y,indexY,dot,determinant]; grind

theorem Z_affine : Affine f.p f.q f.indexZ f.Z := by
  intro x i
  rw [f.Z_dot,f.Z_dot,cell_shift f.hp f.hq,dot_shift]

theorem Y_affine : Affine f.p f.q f.indexY f.Y := by
  intro x i
  rw [f.Y_dot,f.Y_dot,cell_shift f.hp f.hq,dot_shift]

theorem area_pos : 0 < f.area :=
  Int.mul_pos (show 0 < (f.p:Int) by have := f.hp; omega) (show 0 < (f.q:Int) by have := f.hq; omega)

theorem cell_of_rep (x : Site) : Slope.cell f.p f.q (repOf f.p f.q x) = O := by
  simp only [Slope.cell,repOf,O]
  have hi := residue_lt x.1 f.hp
  have hj := residue_lt x.2 f.hq
  apply Prod.ext <;> simp only <;> apply Int.ediv_eq_zero_of_lt <;> omega

theorem cell_pt (x : Site) (z y : Int) :
    Slope.cell f.p f.q (f.pt x z y) = f.idx z y := by
  rw [pt,cell_shift f.hp f.hq,cell_of_rep,O_shift]

theorem rep_id (x : Site) : repOf f.p f.q (repOf f.p f.q x) = repOf f.p f.q x :=
  congrArg Subtype.val (cell_rep f.hp f.hq (Alt.cell f.hp f.hq x))

theorem rep_pt (x : Site) (z y : Int) :
    repOf f.p f.q (f.pt x z y) = repOf f.p f.q x := by rw [pt,rep_shift,rep_id]

theorem Z_pt (x : Site) (z y : Int) : f.Z (f.pt x z y) = z := by
  rw [Z_dot,cell_pt,idx,dot_shift,dot_times,dot_times,indexZ_t,indexZ_s]
  omega

theorem Y_pt (x : Site) (z y : Int) : f.Y (f.pt x z y) = y := by
  rw [Y_dot,cell_pt,idx,dot_shift,dot_times,dot_times,indexY_t,indexY_s]
  omega

theorem point_decomp (x : Site) : f.pt x (f.Z x) (f.Y x) = x := by
  have eq : f.idx (f.Z x) (f.Y x) = Slope.cell f.p f.q x := by
    have h := f.orientation
    apply Prod.ext
    · have h' := congrArg (· * (Slope.cell f.p f.q x).1) h
      simp only [idx,Z,Y,shift,times,determinant] at *
      grind
    · have h' := congrArg (· * (Slope.cell f.p f.q x).2) h
      simp only [idx,Z,Y,shift,times,determinant] at *
      grind
  rw [pt,eq,move_rep f.hp f.hq]

theorem point_zero (z : Int) : f.pt O z 0 = times z f.T := by
  simp only [pt,idx,shift,Int.zero_mul,Int.add_zero,repOf,residue,O,Int.zero_emod,
    Int.toNat_zero,Int.natCast_zero,moveBy,Int.zero_add,T,lattice,times,Int.mul_assoc]

theorem point_step (x : Site) (z y t : Int) :
    f.pt x z (y+t) = shift (f.pt x z y) (times t f.S') := by
  apply Prod.ext <;> simp only [pt,idx,S',lattice,moveBy,times,shift] <;> grind

theorem point_slide (x : Site) (z y t : Int) :
    f.pt x (z+t) y = shift (f.pt x z y) (times t f.T) := by
  apply Prod.ext <;> simp only [pt,idx,T,lattice,moveBy,times,shift] <;> grind

theorem rep_sub (x : Site) (z y : Int) :
    vec (f.pt O z y) (f.pt x z y) = repOf f.p f.q x := by
  apply Prod.ext <;> simp only [vec,pt,O,repOf,residue,moveBy,Int.zero_emod,
    Int.toNat_zero,Int.natCast_zero] <;> omega

theorem proj_t (X : Site) : dot (fullSlope f.p f.q X) f.t = projection X f.T := by
  simp only [fullSlope,dot,projection,T,lattice]; grind

theorem proj_form (n : Site) (σ : Int) :
    dot (fullSlope f.p f.q (direct (f.drive σ) f.axisY n)) f.t = -σ*n.1*f.area := by
  have lin : projection (direct (f.drive σ) f.axisY n) f.T =
      n.1*((-σ)*dot f.axisZ f.T) + n.2*dot f.axisY f.T := by
    simp only [direct,drive,projection,times,dot]
    grind
  rw [proj_t,lin]
  have e : dot f.axisZ f.T = f.area := by
    rw [axisZ,T,lift_lattice,indexZ_t,Int.mul_one]
    rfl
  have d : dot f.axisY f.T = 0 := by rw [axisY,T,lift_lattice,indexY_t,Int.mul_zero]
  rw [e,d]
  grind

theorem drive_eq (σ : Int) (x : Site) :
    projection (f.drive σ) x = -σ * projection f.axisZ x := by
  simp only [drive,times,projection]; grind

theorem coord_error :
    ∃ B : Nat, ∀ x,
      (f.area*f.Z x - projection f.axisZ x).natAbs ≤ B ∧
      (f.area*f.Y x - projection f.axisY x).natAbs ≤ B := by
  obtain ⟨A,hA⟩ := f.Z_affine.error f.hp f.hq
  obtain ⟨B,hB⟩ := f.Y_affine.error f.hp f.hq
  exact ⟨A+B, fun x => ⟨Nat.le_trans (hA x) (Nat.le_add_right _ _),
    Nat.le_trans (hB x) (Nat.le_add_left _ _)⟩⟩

theorem coord_step :
    ∃ B : Nat, ∀ x y, Adj x y →
      (f.Z y-f.Z x).natAbs ≤ B ∧ (f.Y y-f.Y x).natAbs ≤ B := by
  obtain ⟨A,_,hA⟩ := affine_limit f.hp f.hq f.Z_affine
  obtain ⟨B,_,hB⟩ := affine_limit f.hp f.hq f.Y_affine
  refine ⟨A.natAbs+B.natAbs, ?_⟩
  intro x y he
  have := hA x y he
  have := hA y x he.symm
  have := hB x y he
  have := hB y x he.symm
  omega

end Arena.Alt.Face
