import Arena.AltTraceFlat
import Arena.AltTracePanels
import Arena.FiniteExterior

/-! Any true wall or accepted nonempty list of rays supplies a
nonzero supporting direction. The recurrent flat phase is certified
even if the list of rays is empty and the wall witness came from an
auxiliary edge frame. -/
namespace Arena.Alt.Trace
open Arena.Point Arena.Slope Arena.Pinned Arena.Finite

variable {b a : Field} {xs : List (Site × Nat)} {H : Signed} {L : List Panel} {e : Panel}
    {p q : Nat} {V : List Site} {f : Face} {cs : List RayCode}

theorem flat_of_null (hp : 0 < p) (hq : 0 < q) (per : Axial b p q)
    (mem : LinkedList b p q V) (gr : OnGrid p q f) (zero : Null (lifted p q V) f.T) :
    flatTest b p q f.t = true := by
  apply flatTest_complete hp hq per (face_t_ne f)
  intro w lw
  have hw := zero (liftSlope p q w) (List.mem_map.mpr ⟨w,(mem w).mpr lw,rfl⟩)
  change dot (liftSlope p q w) (lattice f.p f.q f.t) ≤ 0 at hw
  rw [gr.1,gr.2,lift_lattice] at hw
  exact Int.le_of_mul_le_mul_left (by rw [Int.mul_zero]; exact hw)
    (show (0:Int) < p*q from Int.mul_pos (by omega) (by omega))

theorem flat_of_wall (hp : 0 < p) (hq : 0 < q) (per : Axial b p q)
    (mem : LinkedList b p q V) (gen : Genuine b p q xs V H e) (wall : e.wall = true) :
    ∃ i, flatTest b p q i = true := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,mode⟩ := gen.check
  rw [ite_eq_left wall] at mode
  obtain ⟨_,_,_,_,_,_,_,_,_,jump,_⟩ := mode
  obtain ⟨c,hi,_,_,grid,rim,hm,_,eq,pos,_⟩ := jump
  let f := readQuad p q c
  have gr : OnGrid p q f := grid
  have mx := (gen.cone f.T).mp (by
    change 0 ≤ dot e.X f.T ∧ 0 ≤ dot e.Y f.T
    rw [eq,faceAxis_null f hi]
    exact ⟨Int.le_refl _,Int.le_of_lt pos⟩)
  refine ⟨f.t,flat_of_null hp hq per mem gr ?_⟩
  intro u hu
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
  have le := mx.2 _ hv
  rw [← lift_pairing p q e.v,← lift_pairing p q v] at le
  have z : dot (liftSlope p q e.v) f.T = 0 := by
    change dot (liftSlope p q e.v) (lattice f.p f.q f.t) = 0
    rw [gr.1,gr.2,lift_lattice,show dot e.v f.t = 0 from rim.1.trans hm,Int.mul_zero]
  exact Int.le_trans le (Int.le_of_eq z)

theorem gate_cases (hp : 0 < p) (hq : 0 < q) (per : Axial b p q)
    (mem : LinkedList b p q V) (gen : ∀ e ∈ L, Genuine b p q xs V H e)
    (yes : checkRays b p q (lifted p q V) cs = true) :
    (cs = [] ∧ ∀ e ∈ L, e.wall = false) ∨ ∃ i, flatTest b p q i = true := by
  cases cs with
  | cons c cs =>
    obtain ⟨gr,zero,_⟩ := (rayCheck_iff per).mp (List.all_eq_true.mp yes c List.mem_cons_self)
    exact .inr ⟨_,flat_of_null hp hq per mem gr zero⟩
  | nil =>
    by_cases wall : ∃ e ∈ L, e.wall = true
    · obtain ⟨e,he,h⟩ := wall
      exact .inr (flat_of_wall hp hq per mem (gen e he) h)
    exact .inl ⟨rfl,fun e he => Bool.eq_false_iff.mpr fun h => wall ⟨e,he,h⟩⟩

#print axioms gate_cases
end Arena.Alt.Trace
