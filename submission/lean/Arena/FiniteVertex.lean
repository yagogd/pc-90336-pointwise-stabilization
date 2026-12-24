import Arena.FiniteDirection
import Arena.FiniteOffer
import Arena.FinitePhase

/-! A single representative, chosen before the direction and both
orientation checks. Exact residual equality is included through PhaseData.
These local tests impose no independent recurrence or accessibility claim. -/

namespace Arena.Finite

open Slope Point

variable {b c : Field} {p q : Nat} {v X Y : Site} {dx dy : Bool} {f : Signed}

def PairVertex (b : Field) (p q : Nat) (v X Y : Site) (dx dy : Bool) : Prop :=
  ∃ f c u, Affine p q v f ∧ PhaseData b c p q f ∧ TestDir c X Y dx dy u ∧
    (¬ ReverseOffer c p q X Y dx) ∧ (¬ ReverseOffer c p q Y X dy)

def SideVertex (b : Field) (p q : Nat) (v X Y : Site) : Prop :=
  ∃ f c u, Affine p q v f ∧ PhaseData b c p q f ∧ 0 < projection Y u ∧
    Polar c u ∧ (¬ ReverseOffer c p q X Y false) ∧ (¬ ReverseOffer c p q (neg X) Y false)

def ConeZero (b : Field) (p q : Nat) (X Y : Site) : Prop :=
  ∃ f c, Affine p q O f ∧ PhaseData b c p q f ∧ ConePolar c X Y

def SideZero (b : Field) (p q : Nat) (Y : Site) : Prop :=
  ∃ f c, Affine p q O f ∧ PhaseData b c p q f ∧ SidePolar c Y

def pairVertexTest (b : Field) (p q : Nat) (v X Y : Site) (dx dy : Bool) : Bool :=
  representativeScan b p q v fun c =>
    directionTest c p q X Y dx dy &&
      (!(offerTest c p q X Y dx) && !(offerTest c p q Y X dy))

def sideVertexTest (b : Field) (p q : Nat) (v X Y : Site) : Bool :=
  representativeScan b p q v fun c =>
    sideDirTest c p q Y &&
      (!(offerTest c p q X Y false) && !(offerTest c p q (neg X) Y false))

def coneZeroTest (b : Field) (p q : Nat) (X Y : Site) : Bool :=
  representativeScan b p q O fun c => conePolarTest c p q X Y

def sideZeroTest (b : Field) (p q : Nat) (Y : Site) : Bool :=
  representativeScan b p q O fun c => sidePolarTest c p q Y

theorem representativePhase_iff (per : Axial b p q) (hp : 0 < p) (hq : 0 < q)
    (v : Site) (test : Field → Bool) :
    representativeScan b p q v test = true ↔
      ∃ f c, Affine p q v f ∧ PhaseData b c p q f ∧ test c = true := by
  rw [representativeScan_iff per hp hq]
  constructor
  · rintro ⟨f,c,ha,st,eq,yes⟩
    have pc : Axial c p q := by
      intro x i j
      apply Int.ofNat_inj.mp
      rw [eq,eq]
      exact ha.res per x (i,j)
    exact ⟨f,c,ha,⟨hp,hq,st,pc,fun x => (eq x).symm⟩,yes⟩
  · rintro ⟨f,c,ha,data,yes⟩
    exact ⟨f,c,ha,data.stable,fun x => (data.residual x).symm,yes⟩

theorem pairVertexTest_iff (per : Axial b p q) (hp : 0 < p) (hq : 0 < q)
    (v X Y : Site) (dx dy : Bool) :
    pairVertexTest b p q v X Y dx dy = true ↔ PairVertex b p q v X Y dx dy := by
  rw [pairVertexTest,representativePhase_iff per hp hq]
  constructor
  · rintro ⟨f,c,ha,data,yes⟩
    simp only [Bool.and_eq_true,not_test,directionTest_iff data.per data.stable hp hq,
      offerTest_iff data.per hp hq] at yes
    obtain ⟨⟨u,dir⟩,ox,oy⟩ := yes
    exact ⟨f,c,u,ha,data,dir,ox,oy⟩
  · rintro ⟨f,c,u,ha,data,dir,ox,oy⟩
    refine ⟨f,c,ha,data,?_⟩
    simp only [Bool.and_eq_true,not_test,directionTest_iff data.per data.stable hp hq,
      offerTest_iff data.per hp hq]
    exact ⟨⟨u,dir⟩,ox,oy⟩

theorem sideVertexTest_iff (per : Axial b p q) (hp : 0 < p) (hq : 0 < q)
    (v X Y : Site) :
    sideVertexTest b p q v X Y = true ↔ SideVertex b p q v X Y := by
  rw [sideVertexTest,representativePhase_iff per hp hq]
  constructor
  · rintro ⟨f,c,ha,data,yes⟩
    simp only [Bool.and_eq_true,not_test,sideDirTest_iff data.per data.stable hp hq,
      offerTest_iff data.per hp hq] at yes
    obtain ⟨⟨u,pos,pol⟩,ox,oy⟩ := yes
    exact ⟨f,c,u,ha,data,pos,pol,ox,oy⟩
  · rintro ⟨f,c,u,ha,data,pos,pol,ox,oy⟩
    refine ⟨f,c,ha,data,?_⟩
    simp only [Bool.and_eq_true,not_test,sideDirTest_iff data.per data.stable hp hq,
      offerTest_iff data.per hp hq]
    exact ⟨⟨u,pos,pol⟩,ox,oy⟩

theorem coneZeroTest_iff (per : Axial b p q) (hp : 0 < p) (hq : 0 < q)
    (X Y : Site) :
    coneZeroTest b p q X Y = true ↔ ConeZero b p q X Y := by
  rw [coneZeroTest,representativePhase_iff per hp hq]
  constructor
  · rintro ⟨f,c,ha,data,yes⟩
    exact ⟨f,c,ha,data,(conePolarTest_iff data.per data.stable hp hq X Y).mp yes⟩
  · rintro ⟨f,c,ha,data,pol⟩
    exact ⟨f,c,ha,data,(conePolarTest_iff data.per data.stable hp hq X Y).mpr pol⟩

theorem sideZeroTest_iff (per : Axial b p q) (hp : 0 < p) (hq : 0 < q)
    (Y : Site) :
    sideZeroTest b p q Y = true ↔ SideZero b p q Y := by
  rw [sideZeroTest,representativePhase_iff per hp hq]
  constructor
  · rintro ⟨f,c,ha,data,yes⟩
    exact ⟨f,c,ha,data,(sidePolarTest_iff data.per data.stable hp hq Y).mp yes⟩
  · rintro ⟨f,c,ha,data,pol⟩
    exact ⟨f,c,ha,data,(sidePolarTest_iff data.per data.stable hp hq Y).mpr pol⟩

end Arena.Finite
