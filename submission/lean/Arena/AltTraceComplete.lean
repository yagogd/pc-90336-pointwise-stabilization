import Arena.AltTracePlans

/-! A uniform finite test is complete in the exterior for all
enumerated masks. A new demand on one tail may be met independently
of every demand on the other. -/
namespace Arena.Alt.Trace
open Arena.Point Arena.Slope Arena.Pinned Arena.Finite

variable {b : Field} {p q P Q D J K L : Nat} {cs : List RayCode} {ns V : List Site}
    {H F : Signed} {base : Region}

theorem Coded.glue (code : Coded p q V cs) (per : Axial b p q) (pl : HasPlane V)
    (grad : GradientBound b J) (near : NearHull p q V F K) (ph : Phases b p q J V F)
    (hp : 0 < P) (hq : 0 < Q) (s : ShapeData ns (lifted p q V) P Q D L H)
    (u : Uniform ns P Q D base) (loc : Local b F)
    (tail : Exterior (fun x => F x = marked H base x)) (A : Nat) :
    ∃ M : Nat, ∀ B ≥ M, ∀ bits : Region, Profile ns P Q D A (rays p q cs) bits →
      Adds base bits A (rays p q cs) →
      tryMatch b p q cs B ns (lifted p q V) P Q D A H base bits = true →
      ∃ U, Local b U ∧ Exterior (fun x => U x = marked H bits x) := by
  cases code with
  | empty =>
    refine ⟨0,?_⟩
    intro B _ bits _ add _
    have eq : bits = base := by
      funext x
      apply Classical.byContradiction
      intro diff
      obtain ⟨r,mem,_⟩ := add.2 x diff
      simp [rays] at mem
    rw [eq]
    exact ⟨F,loc,tail⟩
  | one c f dc side gr sf fa hm lo up =>
    have ready := ph.edge per pl near grad gr sf fa hm lo up
    obtain ⟨M,ok⟩ := glue_mask hp hq s u loc tail ready A
    refine ⟨M,?_⟩
    intro B large bits v adds yes
    have rr : rays p q [c] = [(f.T,faceAxis f true)] := by simp [rays,ray,dc,side]
    have test := List.all_eq_true.mp yes c List.mem_cons_self
    rw [dc,rr] at test
    rw [rr] at v adds
    exact ok B large bits v adds _ test
  | pair c d f g dc dd left right gr sf sg vert =>
    obtain ⟨up,down⟩ := ph.corner per pl near grad gr sf sg vert
    obtain ⟨first,second⟩ := separate_corner vert
    have list : Listed [(f.T,faceAxis f true),(g.T,faceAxis g false)]
        f.T (faceAxis f true) g.T (faceAxis g false) := by
      intro r hr
      exact (List.mem_cons.mp hr).imp_right List.mem_singleton.mp
    obtain ⟨M,ok⟩ := glue_masks hp hq s u loc tail up down first second list A
    refine ⟨M,?_⟩
    intro B large bits v adds yes
    have rr : rays p q [c,d] = [(f.T,faceAxis f true),(g.T,faceAxis g false)] := by
      simp [rays,ray,dc,dd,left,right]
    have test := List.all_eq_true.mp yes c List.mem_cons_self
    have test' := List.all_eq_true.mp yes d (.tail _ List.mem_cons_self)
    rw [dc,rr] at test
    rw [dd,rr] at test'
    rw [rr] at v adds
    exact ok B large bits v adds _ _ test test'

theorem Coded.masks (code : Coded p q V cs) (per : Axial b p q) (pl : HasPlane V)
    (grad : GradientBound b J) (near : NearHull p q V F K) (ph : Phases b p q J V F)
    (hp : 0 < P) (hq : 0 < Q) (s : ShapeData ns (lifted p q V) P Q D L H)
    (u : Uniform ns P Q D base) (loc : Local b F)
    (tail : Exterior (fun x => F x = marked H base x)) (A : Nat) :
    ∃ M : Nat, ∀ B ≥ M, ∀ t : Table,
      let bits := mask ns P Q D A (rays p q cs) base t
      tryMatch b p q cs B ns (lifted p q V) P Q D A H base bits = true →
      ∃ U, Local b U ∧ Exterior (fun x => U x = marked H bits x) := by
  obtain ⟨M,ok⟩ := code.glue per pl grad near ph hp hq s u loc tail A
  exact ⟨M,fun B large t => ok B large _ (mask_profile hp hq u _ _ t) (mask_adds ..)⟩

theorem enumerate_checked {a h : Signed} {A : Nat} (hp : 0 < P) (hq : 0 < Q)
    (s : ShapeData ns V P Q D L H) (u : Uniform ns P Q D base)
    (nonneg : ∀ x, 0 ≤ H x) (tails : Tails b a h)
    (per : Axial b p q) (stable : Stable b) (aff : Affine p q O a)
    (yes : checkRays b p q V cs = true) (one : ∀ x, h x ≤ H x+1)
    (lim : Restricted H base h A (rays p q cs)) :
    ∃ t ∈ maskTables ns P Q D A (rays p q cs),
      let bits := mask ns P Q D A (rays p q cs) base t
      Exterior (fun x => marked H bits x = max (marked H base x) (h x)) ∧
        ∀ B, tryMatch b p q cs B ns V P Q D A H base bits = true := by
  obtain ⟨t,mt,eq⟩ := enumerate hp hq s u tails (checkRays_sound per aff yes) one lim
  exact ⟨t,mt,eq,tryMatch_of_breach hp hq s u (mask_profile hp hq u _ _ t)
    nonneg tails eq per stable aff yes⟩

#print axioms enumerate_checked
#print axioms Coded.glue
#print axioms Coded.masks
end Arena.Alt.Trace
