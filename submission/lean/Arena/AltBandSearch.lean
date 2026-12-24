import Arena.AltBandWindow

/-! A bounded Boolean cylinder test for the exact affine shadow.
Completeness keeps the given slope bound. Soundness only needs the
physical conclusion. -/
namespace Arena.Alt.Face
open Arena.Slope

variable (f : Face)

def flip : Face :=
  { f with
    t := (-f.t.1,-f.t.2)
    s := (-f.s.1,-f.s.2)
    orientation := by simpa [determinant,Int.neg_mul,Int.mul_neg] using f.orientation }

theorem flip_T : f.flip.T = (-f.T.1,-f.T.2) := by
  simp [T,flip,lattice,Int.neg_mul]

theorem flip_Y (x : Site) : f.flip.Y x = -f.Y x := by
  simp only [Y,flip,determinant,Int.neg_mul]
  omega

theorem flip_index (e : Int) :
    times (-e) f.flip.indexY = times e f.indexY := by simp [indexY,flip,times,Int.neg_mul,Int.mul_neg]

def testBand (b : Field) (D : Nat) (k e : Int) (G : Signed) : Bool :=
  if e < 0 then f.flip.risingTest b D k (fun x => ceil k.natAbs (G x))
  else f.risingTest b D k (fun x => ceil k.natAbs (G x))

variable {f} {b : Field} {D : Nat} {k e : Int} {g G : Signed}

theorem BandD.flip (h : f.BandD b D g) : f.flip.BandD b D g := by
  intro r
  obtain ⟨u,hu,cu,sl,eq⟩ := h r
  refine ⟨u,hu,?_,sl,?_⟩
  · rw [flip_T]
    exact cu.neg
  intro x hx
  rw [flip_Y,Int.natAbs_neg] at hx
  exact eq x hx

theorem BandLocal.unflip (h : f.flip.BandLocal b g) : f.BandLocal b g := by
  intro r
  obtain ⟨u,hu,cu,eq⟩ := h r
  rw [flip_T] at cu
  refine ⟨u,hu,?_,?_⟩
  · simpa only [Int.neg_neg] using cu.neg
  intro x hx
  exact eq x (by rwa [flip_Y,Int.natAbs_neg])

theorem testBand_complete (per : Axial b f.p f.q) (hk : 0 < k)
    (h : f.BandD b D (fun x => ceil k (G x))) (e : Int) : f.testBand b D k e G = true := by
  rw [testBand,show (k.natAbs:Int) = k by omega]
  split
  · exact rising_complete (f:=f.flip) per h.flip k
  · exact rising_complete per h k

theorem testBand_sound (per : Axial b f.p f.q) (hk : 0 < k)
    (ag : Affine f.p f.q (times e f.indexY) G) (yes : f.testBand b D k e G = true) :
    f.BandLocal b (fun x => ceil k (G x)) := by
  rw [testBand,show (k.natAbs:Int) = k by omega] at yes
  split at yes
  next neg =>
    have ag' : Affine f.flip.p f.flip.q (times (-e) f.flip.indexY) G := by
      rw [flip_index]
      exact ag
    exact BandLocal.unflip (rising_sound (f:=f.flip) per (f.flip.roundLaw hk ag') hk (by omega) yes)
  next => exact rising_sound per (f.roundLaw hk ag) hk (by omega) yes

#print axioms testBand_complete
#print axioms testBand_sound

end Arena.Alt.Face
