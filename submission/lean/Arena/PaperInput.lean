import Arena.Rounds
import Arena.TorusEffective

/-! Exact translation of dimensions, matrix and physical additions. -/
namespace Arena.Questions
open Torus

def indexTable (a : Rectangle) : Input := (a.1-1,a.2.1-1,a.2.2)

def indexRequest (z : Request) : Query := (indexTable z.1,z.2)

theorem indexTable_pr : Primrec indexTable :=
  (Primrec.nat_sub.comp Primrec.fst (Primrec.const 1)).pair
    ((Primrec.nat_sub.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 1)).pair
      (Primrec.snd.comp Primrec.snd))

theorem indexRequest_pr : Primrec indexRequest :=
  (indexTable_pr.comp Primrec.fst).pair Primrec.snd

theorem raw_eq (a : Rectangle) (hp : 0 < a.1) (hq : 0 < a.2.1) :
    raw (indexTable a) = tiled a := by
  funext x
  simp only [raw,indexTable,residue,width,height,tiled,Nat.sub_add_cancel hp,Nat.sub_add_cancel hq]

theorem stable_eq (a : Rectangle) (hp : 0 < a.1) (hq : 0 < a.2.1)
    (hs : ∀ x, tiled a x ≤ 3) : background (indexTable a) = tiled a := by
  funext x
  change raw (indexTable a) x % 4 = tiled a x
  rw [raw_eq a hp hq,Nat.mod_eq_of_lt (by have := hs x; omega)]

theorem deposit_sum (h : Grid) (xs : List (Point × Nat)) (x : Point) :
    deposit h xs x = h x + (xs.map fun p => if x = p.1 then p.2 else 0).sum := by
  induction xs with
  | nil => simp [deposit]
  | cons p xs ih =>
    obtain ⟨y,m⟩ := p
    simp only [deposit,add,ih,List.map_cons,List.sum_cons]
    omega

theorem start_eq (z : Request) (hp : 0 < z.1.1) (hq : 0 < z.1.2.1) :
    deposit (raw (indexRequest z).1) (indexRequest z).2 = initial z := by
  funext x
  simp only [indexRequest,raw_eq z.1 hp hq,deposit_sum,initial]

/-- Every periodic background is represented with actual positive dimensions. -/
theorem covers (b : Grid) : RankTwo b ↔
    ∃ a : Rectangle, 0 < a.1 ∧ 0 < a.2.1 ∧ tiled a = b := by
  rw [raw_coverage]
  constructor
  · rintro ⟨a,rfl⟩
    let r : Rectangle := (a.1+1,a.2.1+1,a.2.2)
    exact ⟨r,Nat.succ_pos _,Nat.succ_pos _,rfl⟩
  · rintro ⟨a,hp,hq,rfl⟩
    exact ⟨indexTable a,raw_eq a hp hq⟩

end Arena.Questions
