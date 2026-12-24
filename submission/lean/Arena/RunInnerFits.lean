import Arena.RunInnerCore
import Arena.RunInnerRead
import Arena.RunPlace

/-! Compile each of the four boundary conditions directly as a
disjunction. This avoids forming the complement of the full ray
mask, or introducing a quantified variable for its bit value. -/
namespace Arena.Runtime
open Arena.Presburger (Env)
open Arena.Finite Arena.Pinned

variable {H : Signed} {bits C : Region} {e : Panel} {x : Env → Site}

private theorem edge_iff (e : Panel) (H : Signed) (bits C : Region) (y : Site) :
    (C y = true ∨ e.f y + (e.m+1) ≤ H y ∨
      (bits y = true ∧ e.f y + e.m ≤ H y)) ↔
      (C y ≠ true → e.f y + (e.m+1) ≤ Alt.Trace.marked H bits y) := by
  cases h : C y <;> cases b : bits y <;>
    simp [Alt.Trace.marked,b]
  omega

def innerEdge (hH : Height H) (hbits : Zone (fun x => bits x = true))
    (hf : Height e.f) (hC : Zone (fun x => C x = true)) (hx : Place x) :
    Rel (fun ρ => C (x ρ) ≠ true →
      e.f (x ρ) + (e.m+1) ≤ Alt.Trace.marked H bits (x ρ)) :=
  let f := hx.height hf
  let h := hx.height hH
  ((hx.zone hC).or (((f.add (Term.const (e.m+1))).le h).or
    ((hx.zone hbits).and ((f.add (Term.const e.m)).le h)))).congr
      (fun _ => edge_iff _ _ _ _ _)

def innerFits (hH : Height H) (hbits : Zone (fun x => bits x = true))
    (hf : Height e.f) (hC : Zone (fun x => C x = true)) :
    Decidable (Fits H bits e C) := by
  let x := Place.current
  unfold Fits Alt.Trace.Exterior
  apply exteriorSites
  refine hC.imp (((Term.const e.i).lt (x.projection e.X)).and
    (((Term.const e.j).lt (x.projection e.Y)).and
    ((hH.eq (hf.add (Term.const e.m))).and ?_)))
  exact x.allAdj (P:=fun _ y => C y ≠ true → e.f y + (e.m+1) ≤ Alt.Trace.marked H bits y)
    (innerEdge (e:=e) hH hbits hf hC x.E) (innerEdge (e:=e) hH hbits hf hC x.W)
    (innerEdge (e:=e) hH hbits hf hC x.N) (innerEdge (e:=e) hH hbits hf hC x.S)

def innerLanes (rs : Alt.Trace.Rays) (A : Nat) :
    Zone (fun x => Alt.Trace.lanes A rs x = true) := by
  let x := Place.current
  have lane (r : Site × Site) : Zone (Alt.Trace.Lane r.1 r.2 A) :=
    ((x.projection r.2).abs_le A).and ((Term.const 0).le (x.projection r.1))
  exact (Rel.listAny rs lane).congr (fun _ => Alt.Trace.lanes_iff.symm)

#print axioms innerFits
#print axioms innerLanes
end Arena.Runtime
