import Arena.RunPlace
import Arena.FiniteTables

/-! Symbolic reading of finite tables. The direct decoders traverse the
given table, without enumerating a square of potential representatives. -/

namespace Arena.Runtime

open Arena.Presburger (Env)
open Arena.Finite Slope Alt

variable {e f : Env → Int} {x y : Env → Site} {p q : Nat}

def Term.clip (he : Term e) (d : Nat) : Term (fun ρ => clip d (e ρ)) :=
  (Term.nat d).neg.max ((Term.nat d).min he)

def Term.clipEq (he : Term e) (hf : Term f) (d : Nat) :
    Rel (fun ρ => Alt.clip d (e ρ) = Alt.clip d (f ρ)) := by
  by_cases zero : d = 0
  · exact Rel.top.congr (by intro; simp only [true_iff]; unfold Alt.clip; omega)
  let lo := Term.const (-(d:Int))
  let hi := Term.nat d
  exact ((he.eq hf).or (((he.le lo).and (hf.le lo)).or ((hi.le he).and (hi.le hf)))).congr
    (by intro; unfold Alt.clip; omega)

def Term.sameResidue (he : Term e) (hf : Term f) (p : Nat) :
    Rel (fun ρ => residue (e ρ) p = residue (f ρ) p) := by
  by_cases zero : p = 0
  · exact (he.toNat.eq hf.toNat).congr (by intro; simp [zero,residue]; omega)
  by_cases one : p = 1
  · exact Rel.top.congr (by intro; simp [one,residue])
  refine (he.modEq hf p).congr ?_
  intro ρ
  have := Int.emod_nonneg (e ρ) (show (p:Int) ≠ 0 by omega)
  have := Int.emod_nonneg (f ρ) (show (p:Int) ≠ 0 by omega)
  unfold residue
  omega

def Place.same (hx : Place x) (hy : Place y) (ns : List Site) (p q d : Nat) :
    Rel (fun ρ => Same ns p q d (x ρ) (y ρ)) :=
  (hx.fst.sameResidue hy.fst p).and ((hx.snd.sameResidue hy.snd q).and
    (Rel.listAll ns (R := fun n ρ =>
      Alt.clip d (Arena.projection n (x ρ)) = Alt.clip d (Arena.projection n (y ρ)))
      (fun n => (hx.projection n).clipEq (hy.projection n) d)))

def Place.atlasRead (hx : Place x) (ns : List Site) (p q d : Nat) (t : Table) :
    Term (fun ρ => (atlasRead ns p q d t (x ρ) : Int)) :=
  match t with
  | [] => Term.const 0
  | r::t =>
    let eq := (hx.same (Place.const r.1) ns p q d).congr
      (Q:=fun ρ => sameTest ns p q d (x ρ) r.1 = true) (fun _ => sameTest_iff.symm)
    (Term.ite eq (Term.nat r.2) (hx.atlasRead ns p q d t)).congr (fun ρ => by
      change _ = ((bif sameTest ns p q d (x ρ) r.1 then r.2
        else Finite.atlasRead ns p q d t (x ρ) : Nat) : Int)
      cases h : sameTest ns p q d (x ρ) r.1 <;> simp)

def Place.uniformRel (hx : Place x) (ns : List Site) (hp : 0 < p) (hq : 0 < q)
    (d : Nat) {R : Site → Env → Prop} (hr : ∀ y, Rel (R y))
    (hu : ∀ ρ, Uniform ns p q d (fun y => R y ρ)) :
    Rel (fun ρ => R (x ρ) ρ) := by
  refine (Rel.listAny (fortSquare (atlasBound ns p q d))
    (R := fun y ρ => Same ns p q d (x ρ) y ∧ R y ρ)
    (fun y => (hx.same (Place.const y) ns p q d).and (hr y))).congr ?_
  intro ρ
  constructor
  · rintro ⟨y,_,s,u⟩
    exact (hu ρ _ _ s).mpr u
  · intro u
    obtain ⟨y,sm,s⟩ := representative ns hp hq d (x ρ)
    exact ⟨y,(mem_fortSquare ..).mpr (by unfold Arena.radius at sm; omega),s,(hu ρ _ _ s).mp u⟩

def Place.mask (hx : Place x) (ns : List Site) (hp : 0 < p) (hq : 0 < q) (d : Nat)
    (A : Region) (hu : Uniform ns p q d A) : Rel (fun ρ => A (x ρ) = true) :=
  hx.uniformRel ns hp hq d (R := fun y _ => A y = true)
    (fun y => Rel.param (A y = true)) (fun _ => hu.map (· = true))

def Place.read (hx : Place x) (ns : List Site) (hp : 0 < p) (hq : 0 < q) (d : Nat)
    (h : Signed) (hu : Uniform ns p q d h) : Term (fun ρ => h (x ρ)) :=
  .ofGraph (hx.tail.uniformRel ns hp hq d (R := fun y ρ => h y = ρ 0)
    (fun y => (Expr.const (h y)).eq (Expr.atIndex 0)) (fun ρ => hu.map (· = ρ 0)))

def Place.field (hx : Place x) (ns : List Site) (hp : 0 < p) (hq : 0 < q) (d : Nat)
    (b : Field) (hu : Uniform ns p q d b) : Term (fun ρ => (b (x ρ) : Int)) :=
  hx.read ns hp hq d (fun y => (b y : Int)) (hu.map Int.ofNat)

def Place.readRep (hx : Place x) (hp : 0 < p) (hq : 0 < q) (h : Signed) :
    Term (fun ρ => h (Arena.repOf p q (x ρ))) := by
  apply Term.ofGraph
  refine (Rel.listAny (residuesBox p q) (R := fun y ρ =>
    Same [] p q 0 (x (Presburger.tail ρ)) y ∧ h (Arena.repOf p q y) = ρ 0)
    (fun y => (hx.tail.same (Place.const y) [] p q 0).and
      ((Expr.const (h (Arena.repOf p q y))).eq (Expr.atIndex 0)))).congr ?_
  intro ρ
  constructor
  · rintro ⟨y,_,s,eq⟩
    simpa only [Arena.repOf,s.1,s.2.1] using eq
  · intro eq
    let w := x (Presburger.tail ρ)
    have idemp : Arena.repOf p q (Arena.repOf p q w) = Arena.repOf p q w := by
      have t := rep_shift p q (Arena.repOf p q w) (Slope.cell p q w)
      rw [move_rep hp hq w] at t
      exact t.symm
    refine ⟨_,repOf_mem hp hq w,?_,by rw [idemp]; exact eq⟩
    simp only [Arena.repOf,Prod.mk.injEq,Int.ofNat_inj] at idemp
    exact ⟨idemp.1.symm,idemp.2.symm,by simp⟩

def Place.phase (hx : Place x) (hp : 0 < p) (hq : 0 < q) (v : Site) (h : Signed) :
    Term (fun ρ => phase p q v h (x ρ)) :=
  (hx.readRep hp hq h).add ((hx.cell p q).dot v)

def Place.background (hx : Place x) (a : Input) : Term (fun ρ => (background a (x ρ) : Int)) :=
  (hx.readRep (p:=width a) (q:=Arena.height a) (Nat.succ_pos _) (Nat.succ_pos _)
    (fun y => (Arena.background a y:Int))).congr (fun _ =>
      congrArg Int.ofNat ((background_axial a).reduce (Nat.succ_pos _) (Nat.succ_pos _) _))

end Arena.Runtime
