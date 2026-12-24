import Arena.PointInnerTest

/-! Separate the finite traversal of a selection from the only unbounded
geometric query in it. The query will use the integer formula evaluator
and is called only on selected wall panels. -/
namespace Arena.Runtime
open Arena.Finite Arena.Pinned

def innerWith (b : Field) (p q : Nat) (xs : Table) (a : Field)
    (V : List Site) (k : Nat) (t : ShapeCode) (N : Nat) (cs : List Alt.Trace.RayCode)
    (A : Nat) (ns : List Site) (P Q D W : Nat) (ms : List Site) (r B : Nat)
    (cl : SelectionCode) (w : Table) (code : RejectCode)
    (fits : PanelCode → Table → Bool) : Bool :=
  let H := shapeRead V k t
  let rs := Alt.Trace.rays p q cs
  let l := readSelection p q cl
  let U := W * Alt.Trace.period P Q rs
  let bits := trial p q cs A ns P Q D H l w
  !(Alt.Trace.tryMatch b p q cs B ns V P Q D A H (Alt.Trace.base H (plainList l)) bits) ||
    !(cl.all fun z => !(readPanel p q z.1).wall || fits z.1 z.2) ||
    finalTest b p q xs a V k t (Alt.Trace.names ns rs) U U (Alt.Trace.depth D A)
      (totalBits ns W D N bits l) ms r code

variable {b a : Field} {p q k P Q D W N A r B : Nat}
    {xs w : Table} {ns V ms : List Site} {t : ShapeCode}
    {cs : List Alt.Trace.RayCode} {cl : SelectionCode} {code : RejectCode}
    {fits : PanelCode → Table → Bool} {H : Signed} {bits : Region}

theorem allWalls_iff
    (ok : ∀ e u, fits e u = true ↔
      Fits H bits (readPanel p q e) (wallBit ns W D N (readPanel p q e) u)) :
    (cl.all fun z => !(readPanel p q z.1).wall || fits z.1 z.2) = true ↔
      ∀ z ∈ walls (readSelection p q cl), Fits H bits z.1 (wallBit ns W D N z.1 z.2) := by
  simp only [List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true',ok,walls,readSelection,
    List.mem_filter,and_imp,List.forall_mem_map]
  apply forall_congr' fun z => imp_congr_right fun _ => ?_
  cases (readPanel p q z.1).wall <;> simp

theorem innerWith_eq (ok : ∀ e u, fits e u = true ↔
    Fits (shapeRead V k t) (trial p q cs A ns P Q D (shapeRead V k t)
      (readSelection p q cl) w) (readPanel p q e) (wallBit ns W D N (readPanel p q e) u)) :
    innerWith b p q xs a V k t N cs A ns P Q D W ms r B cl w code fits =
      Pinned.innerCase b p q xs a V k t N cs A ns P Q D W ms r B cl w code := by
  classical
  have eq := Bool.eq_iff_iff.mpr ((allWalls_iff (cl:=cl) ok).trans (iff_of_eq decide_eq_true_eq.symm))
  unfold innerWith Pinned.innerCase
  rw [eq]

#print axioms innerWith_eq
end Arena.Runtime
