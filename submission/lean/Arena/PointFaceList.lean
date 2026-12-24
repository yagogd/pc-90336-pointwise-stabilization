import Arena.PointFacet

/-!
A finite list of all required oriented faces. The list is defined by a
direct bounded enumeration, including all short unimodular complements.
The predicates filtering the candidates use only integer comparisons.
-/
namespace Arena.Point

open Arena.Slope

variable {V : List Site} {f g : Face} {p q R : Nat} {hi : Bool}
    {x y u v w t s : Site}

def makeFace (hp : 0 < p) (hq : 0 < q) (t s x y : Site) : Option Face :=
  if un : determinant t s = 1 then
    if pos : 0 ≤ dot x t then
      if proper : dot x s < dot y s then
        some ⟨p,q,hp,hq,t,s,un,dot x t,pos,dot x s,dot y s,proper⟩
      else none
    else none
  else none

def rimTest (V : List Site) (f : Face) (hi : Bool) : Bool :=
  V.any fun v => decide (dot v f.t = f.m ∧ dot v f.s = EndRate f hi)

def facetTest (V : List Site) (f : Face) : Bool :=
  (V.all fun v => decide (dot v f.t ≤ f.m)) &&
  (V.all fun v => decide (dot v f.t = f.m → f.lo ≤ dot v f.s ∧ dot v f.s ≤ f.hi)) &&
  rimTest V f false && rimTest V f true

def shortTest (R : Nat) (f : Face) : Bool :=
  decide (radius f.t ≤ 2*R ∧ radius f.s ≤ radius f.t + 1)

def faceList (hp : 0 < p) (hq : 0 < q) (V : List Site) (R : Nat) : List Face :=
  let raw := (fortSquare (2*R)).flatMap fun t =>
    (fortSquare (2*R+1)).flatMap fun s =>
      V.flatMap fun x => V.filterMap (makeFace hp hq t s x)
  raw.filter fun f => shortTest R f && facetTest V f

theorem makeFace.grid {hp : 0 < p} {hq : 0 < q}
    (h : makeFace hp hq t s x y = some f) : OnGrid p q f := by
  unfold makeFace at h
  split at h
  · split at h
    · split at h
      · cases h
        exact ⟨rfl,rfl⟩
      · contradiction
    · contradiction
  · contradiction

theorem makeFace.complete (hp : 0 < p) (hq : 0 < q)
    (grid : OnGrid p q f) (lo : Rim f false x) (up : Rim f true y) :
    makeFace hp hq f.t f.s x y = some f := by
  have xval : dot x f.s = f.lo := lo.2
  have yval : dot y f.s = f.hi := up.2
  have lower : 0 ≤ dot x f.t := by rw [lo.1]; exact f.nonneg
  have lt : dot x f.s < dot y f.s := by rw [xval,yval]; exact f.proper
  unfold makeFace
  rw [dite_eq_left f.orientation,dite_eq_left lower,dite_eq_left lt]
  cases f with
  | mk p' q' hp' hq' t' s' un m pos l r proper =>
    obtain ⟨rfl,rfl⟩ := grid
    have e : dot x t' = m := lo.1
    change dot x s' = l at xval
    change dot y s' = r at yval
    subst m l r
    rfl

theorem rimTest_iff : rimTest V f hi = true ↔ ∃ v ∈ V, Rim f hi v := by
  simp [rimTest,Rim]

theorem facetTest_iff : facetTest V f = true ↔ Facet V f := by
  simp only [facetTest,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,rimTest_iff]
  constructor
  · rintro ⟨⟨⟨top,span⟩,lo⟩,up⟩
    exact ⟨top,span,fun hi => by cases hi; exact lo; exact up⟩
  · intro h
    exact ⟨⟨⟨h.top,h.range⟩,h.ends false⟩,h.ends true⟩

theorem shortTest_iff : shortTest R f = true ↔ Short R f := by
  simp [shortTest,Short]

theorem faceList_spec (hp : 0 < p) (hq : 0 < q) :
    f ∈ faceList hp hq V R ↔ OnGrid p q f ∧ Short R f ∧ Facet V f := by
  simp only [faceList,List.mem_filter,List.mem_flatMap,List.mem_filterMap,
    Bool.and_eq_true,shortTest_iff,facetTest_iff]
  constructor
  · rintro ⟨⟨t,_,s,_,x,_,y,_,e⟩,short,facet⟩
    exact ⟨makeFace.grid e,short,facet⟩
  · rintro ⟨grid,short,facet⟩
    obtain ⟨x,hx,lo⟩ := facet.ends false
    obtain ⟨y,hy,up⟩ := facet.ends true
    have hs : radius f.s ≤ 2*R+1 := by unfold Short at short; omega
    exact ⟨⟨f.t,radius_mem short.1,f.s,radius_mem hs,x,hx,y,hy,
      makeFace.complete hp hq grid lo up⟩,short,facet⟩

end Arena.Point
