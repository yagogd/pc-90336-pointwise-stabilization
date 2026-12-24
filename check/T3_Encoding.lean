import Arena.Questions

/-!
AUDIT FILE 3.  Imports the statement file only (not the proof library).
Adequacy of `Request` / `tiled` / `initial`:
* every P×Q table of naturals and every finitely supported σ ≥ 0 is represented,
  with the intended values at every physical site, negative coordinates included;
* conversely every request with positive periods is such an instance (no junk);
* every background periodic under a full-rank lattice is some `tiled a`.
-/
open Arena.Questions
namespace AuditEncoding

/-- The exact mathematical data of the problem. -/
structure Data where
  P : Nat
  Q : Nat
  hP : 0 < P
  hQ : 0 < Q
  table : Fin P → Fin Q → Nat
  σ : Point → Nat
  support : List Point
  outside : ∀ x, x ∉ support → σ x = 0

theorem res_lt (x : Int) {p : Nat} (hp : 0 < p) : (x % (p:Int)).toNat < p := by
  have h1 := Int.emod_lt_of_pos x (show (0:Int) < p by omega)
  have h2 := Int.emod_nonneg x (show (p:Int) ≠ 0 by omega)
  omega

/-- The table repeated over the plane. -/
def Data.b (d : Data) (x : Point) : Nat := d.table ⟨_,res_lt x.1 d.hP⟩ ⟨_,res_lt x.2 d.hQ⟩

/-- It is the table on the rectangle [0,P)×[0,Q) at the origin ... -/
theorem b_on_table (d : Data) (i : Fin d.P) (j : Fin d.Q) :
    d.b ((i.val:Int),(j.val:Int)) = d.table i j := by
  have a : ((i.val:Int) % (d.P:Int)).toNat = i.val := by
    rw [Int.emod_eq_of_lt (by omega) (by have := i.isLt; omega)]; omega
  have c : ((j.val:Int) % (d.Q:Int)).toNat = j.val := by
    rw [Int.emod_eq_of_lt (by omega) (by have := j.isLt; omega)]; omega
  simp only [Data.b,a,c]

/-- ... and has both axis periods, so it is the unique periodic extension. -/
theorem b_periodic (d : Data) (x : Point) (m n : Int) :
    d.b (x.1 + m * (d.P:Int), x.2 + n * (d.Q:Int)) = d.b x := by
  simp only [Data.b,Int.add_mul_emod_self_right]

theorem sigma_as_list (S : List Point) : ∀ σ : Point → Nat, (∀ x, x ∉ S → σ x = 0) →
    ∃ L : List (Point × Nat), ∀ x, (L.map fun p => if x = p.1 then p.2 else 0).sum = σ x := by
  induction S with
  | nil => exact fun σ h => ⟨[],fun x => (h x (by simp)).symm⟩
  | cons s S ih =>
    intro σ h
    obtain ⟨L,hL⟩ := ih (fun x => if x = s then 0 else σ x) (fun x hx => by
      by_cases e : x = s
      · simp [e]
      · simp only [ite_eq_right e]; exact h x (by simp [e,hx]))
    refine ⟨(s,σ s)::L,fun x => ?_⟩
    simp only [List.map_cons,List.sum_cons,hL]
    by_cases e : x = s <;> simp [e]

/-- COVERAGE. Every instance of the problem is a `Request` with the same P, Q
and the same initial pile H = b + σ at every site of the plane. -/
theorem every_instance (d : Data) :
    ∃ z : Request, z.1.1 = d.P ∧ z.1.2.1 = d.Q ∧ ∀ x : Point, initial z x = d.b x + d.σ x := by
  obtain ⟨L,hL⟩ := sigma_as_list d.support d.σ d.outside
  refine ⟨((d.P,d.Q,List.ofFn fun i => List.ofFn fun j => d.table i j),L),rfl,rfl,fun x => ?_⟩
  have hi := res_lt x.1 d.hP
  have hj := res_lt x.2 d.hQ
  simp only [initial,tiled,hL,Data.b,List.getD_eq_getElem?_getD,List.getElem?_ofFn,hi,hj,
    ↓reduceDIte,Option.getD_some]

/-- NO JUNK. Every request with positive periods is an instance of the problem. -/
theorem every_request (z : Request) (hP : 0 < z.1.1) (hQ : 0 < z.1.2.1) :
    ∃ d : Data, d.P = z.1.1 ∧ d.Q = z.1.2.1 ∧ ∀ x : Point, initial z x = d.b x + d.σ x := by
  refine ⟨⟨z.1.1,z.1.2.1,hP,hQ,fun i j => (z.1.2.2.getD i.val []).getD j.val 0,
    fun x => (z.2.map fun p => if x = p.1 then p.2 else 0).sum,z.2.map Prod.fst,?_⟩,rfl,rfl,fun x => rfl⟩
  intro x hx
  have gen : ∀ L : List (Point × Nat), x ∉ L.map Prod.fst →
      (L.map fun p => if x = p.1 then p.2 else 0).sum = 0 := by
    intro L
    induction L with
    | nil => simp
    | cons p L ih =>
      intro h
      simp only [List.map_cons,List.mem_cons,not_or] at h
      simp only [List.map_cons,List.sum_cons,ite_eq_right h.1,ih h.2]
  exact gen z.2 hx

/-- "Any full-rank period lattice contains axis periods": a background invariant
under two independent vectors a, c is `tiled` of a table with positive periods. -/
theorem every_lattice (b : Point → Nat) (a c : Point) (full : a.1 * c.2 - a.2 * c.1 ≠ 0)
    (pa : ∀ x : Point, b (x.1 + a.1, x.2 + a.2) = b x)
    (pc : ∀ x : Point, b (x.1 + c.1, x.2 + c.2) = b x) :
    ∃ r : Rectangle, 0 < r.1 ∧ 0 < r.2.1 ∧ tiled r = b := by
  -- integer multiples of a period
  have mult (v : Point) (pv : ∀ x : Point, b (x.1 + v.1, x.2 + v.2) = b x) (k : Int) (x : Point) :
      b (x.1 + k * v.1, x.2 + k * v.2) = b x := by
    have pos : ∀ n : Nat, ∀ x : Point, b (x.1 + (n:Int) * v.1, x.2 + (n:Int) * v.2) = b x := by
      intro n
      induction n with
      | zero => intro x; simp
      | succ n ih =>
        intro x
        have h := pv (x.1 + (n:Int) * v.1, x.2 + (n:Int) * v.2)
        rw [ih x] at h
        rw [← h]
        congr 1
        apply Prod.ext <;> simp only [Int.natCast_add,Int.natCast_one,Int.add_mul,Int.one_mul] <;> omega
    rcases Int.eq_nat_or_neg k with ⟨n,rfl | rfl⟩
    · exact pos n x
    · have h := pos n (x.1 + -(n:Int) * v.1, x.2 + -(n:Int) * v.2)
      rw [← h]
      congr 1
      apply Prod.ext <;> simp only [Int.neg_mul] <;> omega
  let D := (a.1 * c.2 - a.2 * c.1)
  have ax (m n : Int) (x : Point) : b (x.1 + m * D, x.2 + n * D) = b x := by
    have h1 := mult a pa (m * c.2 - n * c.1) x
    have h2 := mult c pc (n * a.1 - m * a.2) (x.1 + (m * c.2 - n * c.1) * a.1, x.2 + (m * c.2 - n * c.1) * a.2)
    rw [h1] at h2
    rw [← h2]
    congr 1
    apply Prod.ext <;> simp only [D] <;> grind
  have ex : ∃ e : Int, (D.natAbs : Int) = e * D := by
    rcases Int.natAbs_eq D with h | h
    · exact ⟨1,by omega⟩
    · exact ⟨-1,by omega⟩
  obtain ⟨e,he⟩ := ex
  have pos : 0 < D.natAbs := by
    have : D ≠ 0 := full
    omega
  refine ⟨(D.natAbs,D.natAbs,List.ofFn fun i : Fin D.natAbs => List.ofFn fun j : Fin D.natAbs =>
    b (i.val,j.val)),pos,pos,funext fun x => ?_⟩
  have hi := res_lt x.1 pos
  have hj := res_lt x.2 pos
  simp only [tiled,List.getD_eq_getElem?_getD,List.getElem?_ofFn,hi,hj,↓reduceDIte,Option.getD_some]
  have h := ax (-(x.1 / (D.natAbs:Int)) * e) (-(x.2 / (D.natAbs:Int)) * e) x
  rw [← h]
  congr 1
  have q1 := Int.emod_add_mul_ediv x.1 (D.natAbs:Int)
  have q2 := Int.emod_add_mul_ediv x.2 (D.natAbs:Int)
  have n1 := Int.emod_nonneg x.1 (show (D.natAbs:Int) ≠ 0 by omega)
  have n2 := Int.emod_nonneg x.2 (show (D.natAbs:Int) ≠ 0 by omega)
  have r1 : -(x.1 / (D.natAbs:Int)) * e * D = -((D.natAbs:Int) * (x.1 / (D.natAbs:Int))) := by
    rw [Int.mul_assoc,← he,Int.neg_mul,Int.mul_comm]
  have r2 : -(x.2 / (D.natAbs:Int)) * e * D = -((D.natAbs:Int) * (x.2 / (D.natAbs:Int))) := by
    rw [Int.mul_assoc,← he,Int.neg_mul,Int.mul_comm]
  apply Prod.ext <;> simp only [r1,r2] <;> omega

/-! Boundary conventions on a 2×3 table: columns first, true residues for negatives,
missing entries zero, extra entries ignored, duplicates in the list add, zero amounts allowed. -/
example : tiled (2,3,[[0,1,2],[3,4,5]]) (0,0) = 0 := by decide
example : tiled (2,3,[[0,1,2],[3,4,5]]) (1,0) = 3 := by decide
example : tiled (2,3,[[0,1,2],[3,4,5]]) (0,2) = 2 := by decide
example : tiled (2,3,[[0,1,2],[3,4,5]]) (-1,-1) = 5 := by decide
example : tiled (2,3,[[0,1,2],[3,4,5]]) (-2,-3) = 0 := by decide
example : tiled (2,3,[[0,1,2],[3,4,5]]) (7,-4) = 5 := by decide
example : tiled (2,3,[[7]]) (1,1) = 0 := by decide
example : tiled (1,1,[[7,8],[9]]) (5,-5) = 7 := by decide
example : initial ((1,1,[[2]]),[((0,0),1),((0,0),4),((3,-1),0)]) (0,0) = 7 := by decide
example : initial ((1,1,[[2]]),[((0,0),1),((0,0),4),((3,-1),0)]) (3,-1) = 2 := by decide
example : initial ((1,1,[[2]]),[((0,0),1),((0,0),4),((3,-1),0)]) (1,0) = 2 := by decide

#print axioms every_instance
#print axioms every_request
#print axioms every_lattice
end AuditEncoding
