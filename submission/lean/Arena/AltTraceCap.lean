import Arena.AltTraceCounter
import Arena.PointLinked
import Arena.AltAxisCost

/-! At an attained nonzero transverse endpoint, an admissible periodic
continuation of an arbitrarily high collar can be taken below the
affine profile everywhere and equal to it throughout the low side. -/
namespace Arena.Alt.Trace
open Arena.Point Arena.Slope

variable {b c : Field} {a h : Signed} {p q : Nat} {t v X Y : Site} {hi : Bool} {f : Face}

def Clippable (b : Field) (X Y : Site) (a : Signed) : Prop :=
  ∀ T : Int, ∃ h, Physical b h ∧ Cyl X h ∧ (∀ x, h x ≤ a x) ∧
    ∀ x, projection Y x ≤ T → h x = a x

theorem clip_below (phase : PhaseData b c p q a) (rec' : Recurrent c)
    (low : Lower (Side Y) a) (growth : Coercive (Side Y) a Y)
    (ny : Y ≠ O) (no : ¬FullFront c Y) (phys : Physical b h)
    (same : ∀ x, projection Y x ≤ radius Y → h x = a x) :
    ∀ x, h x ≤ a x := by
  intro x
  apply Int.le_of_not_gt
  intro bad
  have high : radius Y < projection Y x := Int.lt_of_not_ge (fun e => by
    have := same _ e; omega)
  obtain ⟨B,hB⟩ := low
  obtain ⟨K,hK⟩ := phys.2
  obtain ⟨z,hz,top⟩ := intMax (Side Y 0) (fun y => h y-a y) x (by unfold Side; omega)
    (K+B) (by intro y hy; have := hB y hy; have := hK y; omega)
  let V := h z - a z
  let P := Contact (Side Y) a h 0 V
  have pos : 0 < V := by
    have := top x (by unfold Side; omega)
    unfold V; omega
  have pay : Supported c P := quota_supported (by
    intro y hy
    apply phase.side_quota phys.1 (V:=V) top y hy
    apply Int.le_of_not_gt
    intro far
    have := same y (by omega)
    have h := hy.2
    omega)
  have bd : Point.Capped P Y := by
    obtain ⟨M,hm⟩ := growth (K-V)
    refine ⟨M,?_⟩
    intro y hy
    exact hm y ⟨hy.1,by have := hK y; have := hy.2; omega⟩
  exact no (strip_front phase.stable rec' phase.per phase.hp phase.hq ny pay
    ⟨z,hz,rfl⟩ ⟨0,fun _ e => e.1⟩ bd)

theorem clip_exists (phase : PhaseData b c p q a) (rec' : Recurrent c)
    (low : Lower (Side Y) a) (growth : Coercive (Side Y) a Y)
    (ny : Y ≠ O) (no : ¬FullFront c Y)
    (band : Band b p q t a) (aligned : Point.Aligned p q t Y) (bound : LowCap p q t a) :
    Clippable b (lattice p q t) Y a := by
  intro T
  obtain ⟨A,hA⟩ := aligned.high (max T (radius Y))
  obtain ⟨d,hd⟩ := (level_affine phase.hp phase.hq t).slope_bound phase.hp phase.hq
  obtain ⟨F,ph,cy,eq⟩ := band (A.natAbs+d)
  let G (x : Site) := if level p q t x ≤ A then a x else F x
  have same (x : Site) (hx : projection Y x ≤ max T (radius Y)) : G x = a x := by
    unfold G
    rw [ite_eq_left (show level p q t x ≤ A by
      exact Int.le_of_not_gt (fun e => Int.not_lt_of_ge hx (hA x (Int.le_of_lt e))))]
  have good : Good b G := band.local.good.cut ph.1 (by
    intro x y e hx hy
    have := hd x y e
    exact ⟨(eq x (by omega)).symm,(eq y (by omega)).symm⟩)
  have phys : Physical b G := by
    obtain ⟨B,hB⟩ := bound A
    obtain ⟨C,hC⟩ := ph.2
    refine ⟨good,max B C,?_⟩
    intro x
    unfold G
    split
    next hx => have := hB x hx; omega
    next => have := hC x; omega
  have cyl : Cyl (lattice p q t) G := by
    intro x; unfold G
    rw [level_cyl phase.hp phase.hq t,band.cyl,cy]
  exact ⟨G,phys,cyl,clip_below phase rec' low growth ny no phys (fun x hx => same _ (by omega)),
    fun x hx => same _ (by omega)⟩

theorem Clippable.plus (h : Clippable b X Y a) (m : Int) :
    Clippable b X Y (fun x => a x + m) := by
  intro T
  obtain ⟨g,phys,cy,up,same⟩ := h T
  exact ⟨_,phys.plus m,cy.plus m,fun x => Int.add_le_add_right (up x) _,
    fun x hx => congrArg (· + m) (same x hx)⟩

theorem rim_clip (rim : Point.Rim f hi v) (zero : f.m = 0)
    (pos : if hi then 0 < f.hi else f.lo < 0)
    (af : Affine f.p f.q v a) (phase : PhaseData b c f.p f.q a)
    (rec' : Recurrent c) (band : Band b f.p f.q (bandIndex f hi) a)
    (no : ¬FullFront c (faceAxis f hi)) :
    Clippable b f.T (faceAxis f hi) a := by
  have ny : faceAxis f hi ≠ O := by
    intro e
    have := faceAxis_sign f hi
    rw [e,dot_symm,dot_zero] at this
    split at this <;> omega
  have cl := clip_exists phase rec' (rim.side_lower af zero pos)
    (rim.side_coercive af zero pos) ny no band (face_aligned f hi) (rim.lowCap zero pos a af)
  cases hi
  · have eq : lattice f.p f.q (bandIndex f false) = neg f.T := by
      simp [bandIndex,lattice,neg,Face.T,Int.neg_mul]
    rw [eq] at cl
    intro T
    obtain ⟨G,phys,cy,up,same⟩ := cl T
    exact ⟨G,phys,by simpa only [neg,Int.neg_neg] using cy.neg,up,same⟩
  · exact cl

#print axioms rim_clip
end Arena.Alt.Trace
