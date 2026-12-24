import Arena.TiltTemplate
import Arena.TiltMax

/-! Working on the cylinder of a period. No primitivity or choice of
complement is needed for either of the two gluing lemmas. -/
namespace Arena.Slope

def normal (t : Site) : Site := (-t.2,t.1)
def level (p q : Nat) (t : Site) (x : Site) : Int := determinant t (cell p q x)

def Band (b : Field) (p q : Nat) (t : Site) (g : Signed) : Prop :=
  ∀ r : Nat, ∃ h, Physical b h ∧ Cyl (lattice p q t) h ∧
    ∀ x, (level p q t x).natAbs ≤ r → h x = g x

variable {b : Field} {f g h : Signed} {p q : Nat} {t v s x y : Site}

theorem normal_dot (t i : Site) : dot (normal t) i = determinant t i := by
  simp only [normal,dot,determinant,Int.neg_mul]; omega

theorem dot_left (k : Int) (v i : Site) : dot (times k v) i = k*dot v i := by
  simp only [times,dot,Int.mul_assoc,Int.mul_add]

theorem dot_symm (v i : Site) : dot v i = dot i v := by
  simp only [dot,Int.mul_comm]

theorem normal_orthogonal (t : Site) : dot (normal t) t = 0 := by
  rw [normal_dot]; simp only [determinant,Int.mul_comm,Int.sub_self]

theorem level_affine (hp : 0 < p) (hq : 0 < q) (t : Site) :
    Affine p q (normal t) (level p q t) := by
  intro x i; unfold level; rw [cell_shift hp hq,← normal_dot,dot_shift,normal_dot]

theorem Affine.cyl (hf : Affine p q v f) (ht : dot v t = 0) : Cyl (lattice p q t) f := by
  intro x; rw [← move_shift,hf,ht,Int.add_zero]

theorem level_cyl (hp : 0 < p) (hq : 0 < q) (t : Site) :
    Cyl (lattice p q t) (level p q t) := (level_affine hp hq t).cyl (normal_orthogonal _)

theorem Affine.slope_bound (hf : Affine p q v f) (hp : 0 < p) (hq : 0 < q) :
    ∃ B, SlopeBound f B := by
  obtain ⟨B,hB⟩ := hf.error hp hq
  refine ⟨B+B+radius (liftSlope p q v),?_⟩
  intro x y e
  have b1 := hB x
  have b2 := hB y
  have b3 := dot_adj (liftSlope p q v) e
  have h0 := Int.mul_pos (show (0:Int) < p by omega) (show (0:Int) < q by omega)
  by_cases h : 0 ≤ f y - f x
  · have hh := Int.mul_le_mul_of_nonneg_right (show (1:Int) ≤ (p:Int)*q by omega) h
    rw [Int.one_mul,Int.mul_sub] at hh
    omega
  · omega

theorem level_ball (p q : Nat) (t : Site) (r : Nat) :
    ∃ B : Nat, ∀ x, radius x ≤ r → (level p q t x).natAbs ≤ B := by
  obtain ⟨B,hB⟩ := finite_signed_bound (level p q t) r
  exact ⟨B,fun x hx => hB x (by unfold radius at hx; unfold Box; omega)⟩

theorem Band.local (hf : Band b p q t f) : Local b f := by
  intro r
  obtain ⟨B,hB⟩ := level_ball p q t r
  obtain ⟨h,hh,_,eq⟩ := hf B
  exact ⟨h,hh,fun x hx => eq x (hB x hx)⟩

theorem Band.cyl (hf : Band b p q t f) : Cyl (lattice p q t) f := by
  intro x
  obtain ⟨h,_,hc,eq⟩ := hf ((level p q t x).natAbs + (level p q t (shift x (lattice p q t))).natAbs)
  rw [← eq x (by omega),← eq _ (by omega),hc]

theorem Band.plus (hf : Band b p q t f) (c : Int) : Band b p q t (fun x => f x+c) := by
  intro r
  obtain ⟨h,hh,hc,eq⟩ := hf r
  exact ⟨_,hh.plus c,fun x => congrArg (· + c) (hc x),fun x hx => congrArg (· + c) (eq x hx)⟩

theorem Band.join (hf : Band b p q t f) (hg : Band b p q t g) :
    Band b p q t (fun x => max (f x) (g x)) := by
  intro r
  obtain ⟨h,hh,hc,eq⟩ := hf r
  obtain ⟨w,hw,wc,eq'⟩ := hg r
  refine ⟨_,hh.join hw,?_,?_⟩
  · intro x; dsimp only; rw [hc x,wc x]
  · intro x hx; dsimp only; rw [eq x hx,eq' x hx]

theorem band_constant (hb : Stable b) (p q : Nat) (t : Site) (c : Int) :
    Band b p q t (fun _ => c) :=
  fun _ => ⟨fun _ => c,by simpa using (Physical.zero hb).plus c,fun _ => rfl,fun _ _ => rfl⟩

theorem band_flat (hp : 0 < p) (hq : 0 < q) (t : Site) (hf : Affine p q O f)
    (hg : Good b f) : Band b p q t f := by
  obtain ⟨B,hB⟩ := finite_signed_bound f (p+q)
  have bu (x : Site) : f x ≤ B := by
    have := hB (repOf p q x) (by have := rep_radius hp hq x; unfold Box; unfold radius at this; omega)
    rw [hf.expand hp hq x,dot_symm,dot_zero]; omega
  exact fun _ => ⟨f,⟨hg,B,bu⟩,hf.cyl (by rw [dot_symm,dot_zero]),fun _ _ => rfl⟩

/-- A sharp cut between two good fields is safe when both endpoints
of each crossing edge agree. -/
theorem Good.cut (hf : Good b f) (hg : Good b g) {U : Site → Prop} [DecidablePred U]
    (border : ∀ x y, Adj x y → U x → ¬U y → f x = g x ∧ f y = g y) :
    Good b (fun x => if U x then f x else g x) := by
  intro x
  by_cases hx : U x
  · refine (hf x).lift (by simp [hx]) ?_
    intro y e
    by_cases hy : U y
    · simp [hy]
    · simp [hy,(border x y e hx hy).2]
  · refine (hg x).lift (by simp [hx]) ?_
    intro y e
    by_cases hy : U y
    · simp [hy,(border y x e.symm hy hx).1]
    · simp [hy]

/-- At the high end a physical continuation can be borrowed on one collar. -/
theorem Band.cut (hg : Band b p q t g) (hp : 0 < p) (hq : 0 < q)
    (hf : Good b f) (cyl : Cyl (lattice p q t) f)
    (bu : ∀ A : Int, ∃ B : Int, ∀ x, level p q t x ≤ A → f x ≤ B)
    (eq : ∃ A : Int, ∀ x, A ≤ level p q t x → f x = g x) : Band b p q t f := by
  obtain ⟨A,hA⟩ := eq
  obtain ⟨J,hJ⟩ := (level_affine hp hq t).slope_bound hp hq
  intro r
  let L : Int := A.natAbs + r + J
  obtain ⟨h,hh,hc,he⟩ := hg (L.natAbs+J)
  obtain ⟨B,hB⟩ := bu L
  obtain ⟨C,hC⟩ := hh.2
  refine ⟨fun x => if level p q t x ≤ L then f x else h x,
    ⟨hf.cut hh.1 ?_,max B C,?_⟩,?_,?_⟩
  · intro x y e hx hy
    have := hJ x y e
    dsimp [L] at *
    exact ⟨(hA x (by omega)).trans (he x (by omega)).symm,
      (hA y (by omega)).trans (he y (by omega)).symm⟩
  · intro x; dsimp only; split
    · exact Int.le_trans (hB x (by assumption)) (Int.le_max_left ..)
    · exact Int.le_trans (hC x) (Int.le_max_right ..)
  · intro x; dsimp only; rw [level_cyl hp hq t x,cyl x,hc x]
  · intro x hx; dsimp only; rw [ite_eq_left (by dsimp [L]; omega)]

end Arena.Slope
