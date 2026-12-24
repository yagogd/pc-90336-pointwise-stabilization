import Arena.FiniteFront
import Arena.FiniteCompression
import Arena.PointZero

/-! Effective full-front and polar tests. In the full-front test every
class must pass its local quota, including classes of maximal height. -/

namespace Arena.Finite

open Alt

variable {b : Field} {p q : Nat} {n m u : Site}

def fullInspect (b : Field) (p q : Nat) (n : Site) (a : Field) : Bool :=
  (residuesBox p q).all fun x =>
    decide (b x + incoming (badEdge n 1 0 (periodicLabels p q a) x) x ≤ 3)

def fullFrontTest (b : Field) (p q : Nat) (n : Site) : Bool :=
  decide (n = O) || (labelTables (budget (residuesBox p q) (radius n)) (residuesBox p q)).any
    (fullInspect b p q n)

theorem fullInspect_cell (b : Field) (hp : 0 < p) (hq : 0 < q)
    (n : Site) (a : Field) (i : Cell p q) :
    b i.val + incoming (badEdge n 1 0 (periodicLabels p q a) i.val) i.val ≤ 3 ↔
      Quota (b i.val) (fun e => True ∧ score jumps n i e +
        (a (cell hp hq (e.act i.val)).val : Int) ≤ a i.val) := by
  let P (y : Site) := (periodicLabels p q a y : Int) ≤
    periodicLabels p q a i.val + (projection n y - projection n i.val)
  have missEq : badEdge n 1 0 (periodicLabels p q a) i.val = fun y => miss (P y) := by
    funext y
    simp only [badEdge,Int.natCast_one,Int.one_mul,Int.natCast_zero,Int.add_zero,miss,P]
    split <;> rfl
  have actEq : (fun e : Dir => P (e.act i.val)) = (fun e => True ∧ score jumps n i e +
        (a (cell hp hq (e.act i.val)).val : Int) ≤ a i.val) := by
    funext e
    apply propext
    have read : periodicLabels p q a i.val = a i.val :=
      congrArg (fun z : Cell p q => a z.val) (cell_rep hp hq i)
    simp only [P,read,jump_step n i i.val e,true_and]
    change (a (cell hp hq (e.act i.val)).val : Int) ≤ _ ↔ _
    omega
  rw [missEq,← quota_at b P,actEq]

theorem fullInspect_iff (hb : Stable b) (hp : 0 < p) (hq : 0 < q)
    (n : Site) (a : Field) :
    fullInspect b p q n a = true ↔
      (coast hb hp hq).slow (fun _ => True) (score jumps n) (fun i => (a i.val:Int)) := by
  simp only [fullInspect,List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro test i _
    exact (fullInspect_cell b hp hq n a i).mp (test i.val i.property)
  · intro h x hx
    exact (fullInspect_cell b hp hq n a ⟨x,hx⟩).mpr (h _ trivial)

private theorem score_small (i : Cell p q) (n : Site) (e : Dir) :
    (score jumps n i e).natAbs ≤ radius n := by
  cases e <;> simp [score,jumps,Point.neg,Dir.vec,projection,radius] <;> omega

theorem fullFrontTest_iff (per : Axial b p q) (hb : Stable b) (hp : 0 < p)
    (hq : 0 < q) (n : Site) : fullFrontTest b p q n = true ↔ FullFront b n := by
  rw [fullFrontTest,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true]
  by_cases ne : n = O
  · subst n
    exact iff_of_true (.inl rfl) ⟨_,0,0,Point.whole hb,
      fun x _ => by simp [projection,O],fun _ _ => rfl⟩
  rw [or_iff_right ne,coast_total per hb hp hq ne]
  constructor
  · rintro ⟨a,_,yes⟩
    exact ⟨_,(fullInspect_iff hb hp hq n a).mp yes⟩
  · rintro ⟨v,hv⟩
    let H : Signed := fun x => v (cell hp hq x)
    let s := residuesBox p q
    obtain ⟨f,small,cmp⟩ := compress s (radius n) H
    obtain ⟨a,mem,eq⟩ := table_exists f (budget s (radius n)) s
    have read (i : Cell p q) : a i.val = f i.val := by
      rw [eq _ i.property,Nat.min_eq_left (small _ i.property)]
    refine ⟨a,mem,(fullInspect_iff hb hp hq n a).mpr ?_⟩
    intro i _
    apply (coast hb hp hq).mono _ _ _ (hv i trivial)
    intro e he
    let j := (coast hb hp hq).next i e
    have c := cmp j.val j.property i.val i.property _ (score_small i n e)
    simp only [H,cell_rep] at c
    have ok : score jumps n i e + v j ≤ v i := he.2
    have value := c.mp (by omega)
    refine ⟨trivial,?_⟩
    change score jumps n i e + (a j.val:Int) ≤ a i.val
    rw [read,read]
    omega

def fullNormals (b : Field) (p q : Nat) : List Site :=
  (fortSquare (labelScale p q)).filter (fullFrontTest b p q)

def halfNormals (b : Field) (p q : Nat) : List Site :=
  (fortSquare (labelScale p q)).filter (hasHalfFort b p q)

theorem polar_iff (per : Axial b p q) (hb : Stable b) (hp : 0 < p)
    (hq : 0 < q) (u : Site) :
    Point.Polar b u ↔ ∀ n ∈ fullNormals b p q, projection n u ≤ 0 := by
  constructor
  · intro polar n mem
    have full := (fullFrontTest_iff per hb hp hq n).mp (List.mem_filter.mp mem).2
    exact Int.le_of_not_gt (fun h => polar n h full)
  · intro test n high full
    obtain ⟨m,mem,pos,front⟩ := small_front per hb hp hq high full
    exact Int.not_le_of_gt pos
      (test m (List.mem_filter.mpr ⟨mem,(fullFrontTest_iff per hb hp hq m).mpr front⟩))

theorem strongPolar_iff (per : Axial b p q) (hb : Stable b) (hp : 0 < p)
    (hq : 0 < q) (u : Site) :
    Point.StrongPolar b u ↔ ∀ n ∈ halfNormals b p q, projection n u ≤ 0 := by
  constructor
  · intro polar n mem
    have half := (hasHalfFort_iff per hp hq n).mp (List.mem_filter.mp mem).2
    exact Int.le_of_not_gt (fun h => polar n h half)
  · intro test n high full
    obtain ⟨m,mem,pos,front⟩ := small_half per hb hp hq high full
    exact Int.not_le_of_gt pos
      (test m (List.mem_filter.mpr ⟨mem,(hasHalfFort_iff per hp hq m).mpr front⟩))

end Arena.Finite
