import Arena.AltTraceWidth
import Arena.PointCodes
import Arena.PinCylTest

/-! Total codes for an arbitrary finite collection of proposed rays.
The vector list V is given in physical coordinates. For the sound
direction the list of rays has no promised order, geometric provenance,
or cardinality. -/
namespace Arena.Alt.Trace
open Arena.Point Arena.Slope Arena.Finite

abbrev RayCode := Quad × Bool × Nat

def ray (p q : Nat) (c : RayCode) : Site × Site :=
  let f := readQuad p q c.1
  (f.T,faceAxis f c.2.1)

def rays (p q : Nat) (cs : List RayCode) : Rays := cs.map (ray p q)

def rayCheck (b : Field) (p q : Nat) (V : List Site) (c : RayCode) : Bool :=
  let f := readQuad p q c.1
  gridTest p q f && (V.all fun n => decide (projection n f.T ≤ 0)) &&
    f.cylTest b c.2.2

def checkRays (b : Field) (p q : Nat) (V : List Site) (cs : List RayCode) : Bool :=
  cs.all (rayCheck b p q V)

def tryMatch (b : Field) (p q : Nat) (cs : List RayCode) (B : Nat)
    (ns V : List Site) (P Q D A : Nat) (H : Signed) (base bits : Region) : Bool :=
  cs.all fun c => matchTest (readQuad p q c.1) b c.2.2 B ns V P Q D A (rays p q cs) H base bits

variable {b : Field} {p q P Q D A L : Nat} {ns V : List Site}
    {cs : List RayCode} {c : RayCode} {a H h : Signed} {base bits : Region}

theorem rayCheck_iff (per : Axial b p q) :
    rayCheck b p q V c = true ↔
      let f := readQuad p q c.1
      OnGrid p q f ∧ Null V f.T ∧ CylGradient b f.T c.2.2 := by
  simp only [rayCheck,Bool.and_eq_true,gridTest_iff,List.all_eq_true,decide_eq_true_eq]
  let f := readQuad p q c.1
  have test (gr : OnGrid p q f) : f.cylTest b c.2.2 = true ↔ CylGradient b f.T c.2.2 :=
    Face.cylTest_iff (by rw [gr.1,gr.2]; exact per)
  exact ⟨fun ⟨⟨gr,n⟩,ok⟩ => ⟨gr,n,(test gr).mp ok⟩,
    fun ⟨gr,n,g⟩ => ⟨⟨gr,n⟩,(test gr).mpr g⟩⟩

theorem rayCheck_sound (per : Axial b p q) (aff : Affine p q O a)
    (yes : rayCheck b p q V c = true) : RaySpec b a V (ray p q c).1 (ray p q c).2 := by
  let f := readQuad p q c.1
  obtain ⟨gr,n,_⟩ := (rayCheck_iff per).mp yes
  change OnGrid p q f at gr
  have bg : Axial b f.p f.q := by rw [gr.1,gr.2]; exact per
  have af : Affine f.p f.q O a := by rw [gr.1,gr.2]; exact aff
  exact ⟨bg.period f.t.1 f.t.2,af.cyl (t:=f.t) (by rw [dot_symm,dot_zero]),
    tangent_det _ _,faceAxis_null _ _,n⟩

theorem checkRays_sound (per : Axial b p q) (aff : Affine p q O a)
    (yes : checkRays b p q V cs = true) : AdmissibleRays b a V (rays p q cs) := by
  intro r hr
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hr
  exact rayCheck_sound per aff (List.all_eq_true.mp yes _ hc)

theorem tryMatch_of_breach (hp : 0 < P) (hq : 0 < Q) (s : ShapeData ns V P Q D L H)
    (u : Uniform ns P Q D base) (v : Profile ns P Q D A (rays p q cs) bits)
    (nonneg : ∀ x, 0 ≤ H x) (tails : Tails b a h)
    (eq : Exterior (fun x => marked H bits x = max (marked H base x) (h x)))
    (per : Axial b p q) (stable : Stable b) (aff : Affine p q O a)
    (yes : checkRays b p q V cs = true) (B : Nat) :
    tryMatch b p q cs B ns V P Q D A H base bits = true := by
  apply List.all_eq_true.mpr
  intro c hc
  have ok := List.all_eq_true.mp yes _ hc
  obtain ⟨gr,_,grad⟩ := (rayCheck_iff per).mp ok
  have bg : Axial b (readQuad p q c.1).p (readQuad p q c.1).q := by
    rw [gr.1,gr.2]; exact per
  exact matchTest_of_breach hp hq s u v nonneg tails eq bg stable grad
    (rayCheck_sound per aff ok) B

#print axioms checkRays_sound
#print axioms tryMatch_of_breach
end Arena.Alt.Trace
