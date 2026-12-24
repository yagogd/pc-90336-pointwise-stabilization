import Arena.AltTraceWindow
import Arena.TiltCylinder

/-! A finite checker for the equality W = max(V,G) on a specified
window. V and W may have any common multiple of the basic period. -/
namespace Arena.Alt.Face
open Arena.Slope

variable (f : Face)

def cellField (v : Field) : Signed := fun x => v (f.slice x)
def cellRadius (B : Nat) := f.reach 0 (f.collar B)
def matchBound (D B : Nat) (W : Signed) := (W O).natAbs + D*f.cellRadius B

def matchCheck (B k : Nat) (V W g : Signed) : Bool :=
  (fortSquare (f.reach k B)).all fun x =>
    decide (B < (f.Y x).natAbs) || decide (W x = max (V x) (g x))

def windowMatch (b : Field) (D B k : Nat) (V W : Signed) : Bool :=
  (labelTables (f.matchBound D B W) (fortSquare (f.cellRadius B))).any fun v =>
    f.matchCheck B k V W (f.cellField v) && f.windowTest b D B (f.cellField v)

def Window (B : Nat) (V W G : Signed) : Prop :=
  ∀ x, (f.Y x).natAbs ≤ B → W x = max (V x) (G x)

variable {f} {b : Field} {V W g h : Signed} {D B k : Nat}

theorem cell_cyl (f : Face) (v : Field) : Cyl f.T (f.cellField v) := by
  intro x; simp only [cellField,slice_cyl]

theorem Window.check (a : f.Window B V W g) (k : Nat) :
    f.matchCheck B k V W g = true := by
  simp only [matchCheck,List.all_eq_true,Bool.or_eq_true,decide_eq_true_eq]
  intro x _
  by_cases hx : (f.Y x).natAbs ≤ B
  · exact .inr (a _ hx)
  · exact .inl (by omega)

theorem slice_multi (ck : Cyl (times k f.T) h) (x : Site) :
    h (f.pt x (f.Z x % (k:Int)) (f.Y x)) = h x := by
  let i := f.Z x / (k:Int)
  let a := f.Z x % (k:Int)
  have e : x = shift (f.pt x a (f.Y x)) (times i (times k f.T)) := by
    have sc : times i (times k f.T) = times ((k:Int)*i) f.T := by
      simp only [times,Prod.ext_iff]; grind
    rw [sc,← point_slide,show a+(k:Int)*i = f.Z x from Int.emod_add_mul_ediv _ _,point_decomp]
  exact ((congrArg h e).trans (ck.multiple i _)).symm

theorem window_of_check (pk : 0 < k) (v : Cyl (times k f.T) V) (w : Cyl (times k f.T) W)
    (cy : Cyl f.T g) (ok : f.matchCheck B k V W g = true) : f.Window B V W g := by
  simp only [matchCheck,List.all_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
  intro x hx
  let y := f.pt x (f.Z x % (k:Int)) (f.Y x)
  have rad : radius y ≤ f.reach k B := by
    apply f.pt_radius _ _ hx
    have := Int.emod_nonneg (f.Z x) (show (k:Int) ≠ 0 by omega)
    have := Int.emod_lt_of_pos (f.Z x) (show 0 < (k:Int) by omega)
    omega
  have sm : (f.Y y).natAbs ≤ B := by unfold y; rw [Y_pt]; exact hx
  have eq := (ok y ((mem_fortSquare ..).mpr (by unfold radius at rad; omega))).resolve_left
    (Nat.not_lt_of_ge sm)
  unfold y at eq
  rwa [slice_multi w,slice_multi v,slice_multi (f:=f) (k:=k) (cy.multiple k)] at eq

theorem windowMatch_sound (per : Axial b f.p f.q) (pk : 0 < k)
    (v : Cyl (times k f.T) V) (w : Cyl (times k f.T) W)
    (ok : f.windowMatch b D B k V W = true) :
    ∃ G, Physical b G ∧ Cyl f.T G ∧ f.Window B V W G := by
  simp only [windowMatch,List.any_eq_true,Bool.and_eq_true] at ok
  obtain ⟨t,_,a,u⟩ := ok
  have check := window_of_check pk v w (f.cell_cyl t) a
  obtain ⟨G,ph,cy,eq⟩ := windowTest_sound per (f.cell_cyl t) u
  exact ⟨G,ph,cy,fun x hx => by rw [eq x hx]; exact check x hx⟩

theorem windowMatch_cyl (per : Axial b f.p f.q) (stable : Stable b)
    (grad : CylGradient b f.T D) (nonneg : ∀ x, 0 ≤ V x) (k : Nat)
    (ph : Physical b h) (cy : Cyl f.T h) (win : f.Window B V W h) :
    f.windowMatch b D B k V W = true := by
  let G (x : Site) := max (h x) 0
  have phys : Physical b G := ph.join (Physical.zero stable)
  have cyl : Cyl f.T G := by intro x; unfold G; rw [cy]
  have sl : SlopeBound G D := by
    intro x y he
    have := grad _ phys.hold cyl.hold x y he
    dsimp only at this
    omega
  have same : f.Window B V W G := by
    intro x hx
    have := nonneg x
    have := win x hx
    unfold G; omega
  obtain ⟨t,mem,eq⟩ := table_exists (fun x => (G x).toNat)
    (f.matchBound D B W) (fortSquare (f.cellRadius B))
  have agree (x : Site) (hx : (f.Y x).natAbs ≤ f.collar B) : f.cellField t x = G x := by
    have rad : radius (f.slice x) ≤ f.cellRadius B := f.slice_radius hx
    have upper := sl.origin (f.slice x)
    have := Nat.mul_le_mul_left D rad
    have := same O (by simp [Y_zero])
    have low : 0 ≤ G x := Int.le_max_right ..
    unfold cellField
    rw [eq _ ((mem_fortSquare ..).mpr (by unfold radius at rad; omega)),f.slice_eq cyl]
    rw [f.slice_eq cyl] at upper
    unfold matchBound
    omega
  have pat : f.Patch b D (f.collar B) (f.cellField t) G :=
    ⟨phys,cyl,sl,fun x hx => (agree x hx).symm⟩
  have check : f.Window B V W (f.cellField t) := by
    intro x hx
    rw [agree x (by simp [collar]; omega)]
    exact same x hx
  simp only [windowMatch,List.any_eq_true,Bool.and_eq_true]
  exact ⟨t,mem,check.check k,windowTest_complete per pat⟩

theorem windowMatch_complete (per : Axial b f.p f.q) (stable : Stable b)
    (grad : GradientBound b D) (nonneg : ∀ x, 0 ≤ V x) (k : Nat)
    (ph : Physical b h) (cy : Cyl f.T h) (win : f.Window B V W h) :
    f.windowMatch b D B k V W = true :=
  windowMatch_cyl per stable (cyl_gradient grad _) nonneg k ph cy win

#print axioms windowMatch_cyl
#print axioms windowMatch_sound
#print axioms windowMatch_complete

end Arena.Alt.Face
