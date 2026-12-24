import Arena.AltCheck
import Arena.FiniteVertex
import Arena.PointScan
import Arena.TiltRadius
import Arena.Point

/-! The two orientations of a corner share one phase and one direction.
The endpoint with zero increment is tested by universal polarity. -/
namespace Arena.Alt
open Arena.Point Arena.Finite Arena.Slope

def axisOK (b : Field) (f : Face) (hi dual : Bool) : Bool :=
  if dual then f.doubleTest b hi
  else decide (f.m = 0) && (if hi then decide (0 < f.hi) else decide (f.lo < 0))

def eitherBit (test : Bool → Bool) : Bool := test false || test true

def pairOK (b : Field) (f g : Face) (v : Site) (hi : Bool) : Bool :=
  let X := faceAxis g (!hi)
  let Y := faceAxis f hi
  if v = O then coneZeroTest b f.p f.q X Y else
    eitherBit fun dx => axisOK b f hi dx && eitherBit fun dy =>
      axisOK b g (!hi) dy && pairVertexTest b f.p f.q v X Y dx dy

def sideOK (b : Field) (f : Face) (hi : Bool) : Bool :=
  if segSlope f hi = O then sideZeroTest b f.p f.q (faceAxis f hi)
  else sideVertexTest b f.p f.q (segSlope f hi) f.axisZ (faceAxis f hi)

def polygonOK (b : Field) (p q R : Nat) : Bool :=
  polygonScan p q R (fun f => f.faceTest b (regularGradient p q (R+1))) (pairOK b)

def segmentOK (b : Field) (p q R : Nat) : Bool :=
  segmentScan p q R (fun f => f.faceTest b (regularGradient p q (R+1))) (sideOK b)

def solve (a : Input) : Bool :=
  let p := width a
  let q := height a
  let R := budgetRadius p q
  pointTest a || polygonOK (background a) p q R || segmentOK (background a) p q R

variable {b : Field} {f : Face}

theorem axisOK_double (b : Field) (f : Face) (hi : Bool) :
    axisOK b f hi true = f.doubleTest b hi := rfl

theorem axisOK_simple (b : Field) (f : Face) (hi : Bool) :
    axisOK b f hi false = true ↔ f.m = 0 ∧ (if hi then 0 < f.hi else f.lo < 0) := by
  cases hi <;> simp [axisOK]

theorem eitherBit_iff (test : Bool → Bool) : eitherBit test = true ↔ ∃ d, test d = true := by
  rw [eitherBit,Bool.or_eq_true]
  constructor
  · exact fun e => e.elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
  · rintro ⟨_|_,h⟩
    · exact .inl h
    · exact .inr h

theorem pairOK_iff (per : Axial b f.p f.q) (g : Face) (v : Site) (hi : Bool) :
    pairOK b f g v hi = true ↔
      if v = O then ConeZero b f.p f.q (faceAxis g (!hi)) (faceAxis f hi)
      else ∃ dx dy, axisOK b f hi dx = true ∧ axisOK b g (!hi) dy = true ∧
        PairVertex b f.p f.q v (faceAxis g (!hi)) (faceAxis f hi) dx dy := by
  unfold pairOK
  dsimp only
  split
  · exact coneZeroTest_iff per f.hp f.hq _ _
  · simp only [eitherBit_iff,Bool.and_eq_true,pairVertexTest_iff per f.hp f.hq]
    exact ⟨fun ⟨dx,hx,dy,hy,h⟩ => ⟨dx,dy,hx,hy,h⟩,
      fun ⟨dx,dy,hx,hy,h⟩ => ⟨dx,hx,dy,hy,h⟩⟩

theorem sideOK_iff (per : Axial b f.p f.q) (hi : Bool) :
    sideOK b f hi = true ↔
      if segSlope f hi = O then SideZero b f.p f.q (faceAxis f hi)
      else SideVertex b f.p f.q (segSlope f hi) f.axisZ (faceAxis f hi) := by
  unfold sideOK
  split
  · exact sideZeroTest_iff per f.hp f.hq _
  · exact sideVertexTest_iff per f.hp f.hq _ _ _

end Arena.Alt
