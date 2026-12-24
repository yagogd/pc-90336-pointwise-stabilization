import Arena.PointSegment

/-!
Bounded codes for the period lattices of all required faces. Each test
inspects only the integer fields of a decoded face. Failed decoding uses
a fixed face, which is subject to the same grid and admissibility checks.
-/
namespace Arena.Point

open Arena.Slope

abbrev Quad := (Site × Site) × (Site × Site)

def pairs {α β : Type} (L : List α) (M : List β) : List (α × β) :=
  L.flatMap fun x => M.map fun y => (x,y)

theorem pairs_mem {α β : Type} {L : List α} {M : List β} {x : α} {y : β} :
    (x,y) ∈ pairs L M ↔ x ∈ L ∧ y ∈ M := by
  simp [pairs]

def quadList (R : Nat) : List Quad :=
  pairs (pairs (fortSquare (2*R)) (fortSquare (2*R+1)))
    (pairs (fortSquare R) (fortSquare R))

def dummyFace : Face := ⟨1,1,by decide,by decide,(1,0),(0,1),by decide,0,by decide,0,1,by decide⟩

def ValidQuad (p q : Nat) (c : Quad) : Prop :=
  0 < p ∧ 0 < q ∧ determinant c.1.1 c.1.2 = 1 ∧
  0 ≤ dot c.2.1 c.1.1 ∧ dot c.2.1 c.1.2 < dot c.2.2 c.1.2

instance validQuadDec (p q : Nat) (c : Quad) : Decidable (ValidQuad p q c) := by
  unfold ValidQuad
  infer_instance

def readQuad (p q : Nat) (c : Quad) : Face :=
  if h : ValidQuad p q c then
    ⟨p,q,h.1,h.2.1,c.1.1,c.1.2,h.2.2.1,dot c.2.1 c.1.1,h.2.2.2.1,
      dot c.2.1 c.1.2,dot c.2.2 c.1.2,h.2.2.2.2⟩
  else dummyFace

def gridTest (p q : Nat) (f : Face) : Bool := decide (f.p = p ∧ f.q = q)

def usable (p q R : Nat) (V : List Site) (f : Face) : Bool :=
  gridTest p q f && shortTest R f && facetTest V f

def whenTrue (a d : Bool) : Bool := !a || d

def checkFaces (p q R : Nat) (V : List Site) (F : Face → Bool) : Bool :=
  (quadList R).all fun c =>
    let f := readQuad p q c
    whenTrue (usable p q R V f) (F f)

variable {V : List Site} {f g : Face} {p q R : Nat} {hi : Bool}
    {x y : Site} {F : Face → Bool}

theorem whenTrue_iff {a d : Bool} : whenTrue a d = true ↔ (a = true → d = true) := by
  cases a <;> cases d <;> decide

theorem gridTest_iff : gridTest p q f = true ↔ OnGrid p q f := by
  simp [gridTest,OnGrid]

theorem usable_iff : usable p q R V f = true ↔ OnGrid p q f ∧ Short R f ∧ Facet V f := by
  simp only [usable,Bool.and_eq_true,gridTest_iff,shortTest_iff,facetTest_iff,and_assoc]

theorem readQuad_complete (grid : OnGrid p q f) (lo : Rim f false x) (up : Rim f true y) :
    readQuad p q ((f.t,f.s),(x,y)) = f := by
  have xval : dot x f.s = f.lo := lo.2
  have yval : dot y f.s = f.hi := up.2
  have lower : 0 ≤ dot x f.t := by rw [lo.1]; exact f.nonneg
  have lt : dot x f.s < dot y f.s := by rw [xval,yval]; exact f.proper
  have ok : ValidQuad p q ((f.t,f.s),(x,y)) :=
    ⟨grid.1 ▸ f.hp,grid.2 ▸ f.hq,f.orientation,lower,lt⟩
  unfold readQuad
  rw [dite_eq_left ok]
  cases f with
  | mk p' q' hp' hq' t' s' un m pos l r proper =>
    obtain ⟨rfl,rfl⟩ := grid
    have e : dot x t' = m := lo.1
    change dot x s' = l at xval
    change dot y s' = r at yval
    subst m l r
    rfl

theorem quad_hit (grid : OnGrid p q f) (short : Short R f)
    (lo : Rim f false x) (up : Rim f true y) (bx : radius x ≤ R) (by' : radius y ≤ R) :
    ∃ c ∈ quadList R, readQuad p q c = f := by
  have bs : radius f.s ≤ 2*R+1 := by unfold Short at short; omega
  exact ⟨_,pairs_mem.mpr ⟨pairs_mem.mpr ⟨radius_mem short.1,radius_mem bs⟩,
    pairs_mem.mpr ⟨radius_mem bx,radius_mem by'⟩⟩,readQuad_complete grid lo up⟩

theorem checkFaces_iff (bound : BoundedList V R) :
    checkFaces p q R V F = true ↔
      ∀ f, OnGrid p q f → Short R f → Facet V f → F f = true := by
  simp only [checkFaces,List.all_eq_true,whenTrue_iff,usable_iff]
  constructor
  · intro test f grid short facet
    obtain ⟨x,hx,lo⟩ := facet.ends false
    obtain ⟨y,hy,up⟩ := facet.ends true
    obtain ⟨c,hc,eq⟩ := quad_hit grid short lo up (bound _ hx) (bound _ hy)
    have h := test c hc
    rw [eq] at h
    exact h ⟨grid,short,facet⟩
  · exact fun test _ _ ok => test _ ok.1 ok.2.1 ok.2.2

end Arena.Point
