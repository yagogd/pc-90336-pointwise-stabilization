import Arena.FiniteUniform

/-! The reference function of a family of sectors is the rounded
support of finitely many integral physical slopes, with zero included.
Only bounded corrections need a table. A normal at a tie need not be
chosen canonically. All maximizing comparisons, and all differences
over a single edge, are constant on finite signatures. -/

namespace Arena.Finite

open Slope Alt

def support (V : List Site) (x : Site) : Int :=
  V.foldr (fun v m => max (projection v x) m) 0

def plane (V : List Site) (k : Nat) : Signed := fun x => support V x / (k : Int)

def Shape (V : List Site) (k : Nat) (h : Signed) : Prop :=
  ∃ (ns : List Site) (P Q D : Nat), 0 < k ∧ 0 < P ∧ 0 < Q ∧
    Uniform ns P Q D (fun x => h x - plane V k x)

def Sectorial (h : Signed) : Prop := ∃ V k, Shape V k h

def planeNormals (V : List Site) : List Site :=
  (O::V).flatMap (fun n => (O::V).map (fun m => vec n m))

def planeDepth (V : List Site) : Nat := 2 * atlasSize (planeNormals V) + 1

variable {V ns : List Site} {p q k D : Nat} {n m x y z : Site} {h : Signed}

theorem support_nonneg (V : List Site) (x : Site) : 0 ≤ support V x := by
  induction V with
  | nil => exact Int.le_refl _
  | cons n V ih => exact Int.le_trans ih (Int.le_max_right ..)

private theorem support_ge_mem (hn : n ∈ V) (x : Site) : projection n x ≤ support V x := by
  induction V with
  | nil => simp at hn
  | cons m V ih =>
    rcases List.mem_cons.mp hn with rfl|hn
    · exact Int.le_max_left ..
    · exact Int.le_trans (ih hn) (Int.le_max_right ..)

theorem support_ge (hn : n ∈ O::V) (x : Site) : projection n x ≤ support V x := by
  rcases List.mem_cons.mp hn with rfl|hn
  · have eq : projection O x = 0 := by simp [projection,O]
    rw [eq]; exact support_nonneg V x
  exact support_ge_mem hn x

theorem support_hit (V : List Site) (x : Site) :
    ∃ n ∈ O::V, support V x = projection n x := by
  induction V with
  | nil => exact ⟨O,.head _,by simp [support,projection,O]⟩
  | cons v V ih =>
    obtain ⟨n,hn,hit⟩ := ih
    change ∃ n ∈ O::v::V, max (projection v x) (support V x) = projection n x
    by_cases h : support V x ≤ projection v x
    · exact ⟨v,.tail _ (.head _),Int.max_eq_left h⟩
    exact ⟨n,by simp only [List.mem_cons] at hn ⊢; exact hn.imp_right Or.inr,
      (Int.max_eq_right (by omega)).trans hit⟩

theorem planeNormals_mem (hn : n ∈ O::V) (hm : m ∈ O::V) :
    vec n m ∈ planeNormals V :=
  List.mem_flatMap.mpr ⟨n,hn,List.mem_map.mpr ⟨m,hm,rfl⟩⟩

theorem pair_projection (n m x : Site) :
    projection (vec n m) x = projection m x - projection n x := by
  change dot (vec n m) x = dot m x - dot n x
  rw [dot_symm,dot_vec,dot_symm x m,dot_symm x n]

theorem same_hit (same : Same (planeNormals V) p q D x y) (pos : 0 < D)
    (hn : n ∈ O::V) (eq : support V x = projection n x) :
    support V y = projection n y := by
  obtain ⟨m,hm,hit⟩ := support_hit V y
  have cmp := (uniform_clip (r:=0) same (planeNormals_mem hn hm) (by omega)).2
  rw [pair_projection,pair_projection] at cmp
  have := support_ge hm x
  have := support_ge hn y
  omega

theorem same_projection (hk : 0 < k) (s : Same ns k k D x y) (n : Site) :
    ∃ i : Int, projection n y = projection n x + i*k := by
  have ex (a b : Int) (e : residue a k = residue b k) :
      b = a + (b/k-a/k)*(k:Int) := by
    have := residue_expand a hk
    have hb := residue_expand b hk
    rw [← e] at hb
    rw [Int.sub_mul]
    omega
  let i := y.1/k - x.1/k
  let j := y.2/k - x.2/k
  have hx : y.1 = x.1 + i*k := ex _ _ s.1
  have hy : y.2 = x.2 + j*k := ex _ _ s.2.1
  refine ⟨n.1*i+n.2*j,?_⟩
  unfold projection
  rw [hx,hy,Int.mul_add,Int.mul_add,Int.add_mul,Int.mul_assoc,Int.mul_assoc]
  omega

theorem adjacent_support (same : Same (planeNormals V) k k (planeDepth V) x y)
    (hk : 0 < k) (hz : radius z = 1) :
    ∃ i : Int, support V y = support V x + i*k ∧
      support V (shift y z) = support V (shift x z) + i*k := by
  have pos : 0 < planeDepth V := Nat.succ_pos _
  have s' : Same (planeNormals V) k k 1 (shift x z) (shift y z) :=
    same.translate hk hk z (by rw [hz,Nat.mul_one]; unfold planeDepth; omega)
  obtain ⟨n,hn,eq⟩ := support_hit V x
  obtain ⟨m,hm,hit⟩ := support_hit V (shift x z)
  have ey := same_hit same pos hn eq
  have hy := same_hit s' (by decide) hm hit
  obtain ⟨i,ei⟩ := same_projection hk same n
  have cmp := support_ge hm x
  have best := support_ge hn (shift x z)
  have mem := planeNormals_mem hn hm
  have size := projection_size (vec n m) z
  rw [hz,Nat.mul_one,pair_projection] at size
  have limit := atlasSize_le mem
  rw [projection_shift] at hit best
  have small : (projection (vec n m) x).natAbs < planeDepth V := by
    rw [pair_projection]
    unfold planeDepth
    omega
  have ties := clip_small (same.2.2 _ mem) small
  rw [pair_projection,pair_projection] at ties
  rw [projection_shift] at hy
  exact ⟨i,by omega,by omega⟩

theorem plane_step (V : List Site) (hk : 0 < k) (hz : radius z = 1) :
    Uniform (planeNormals V) k k (planeDepth V)
      (fun x => plane V k (shift x z) - plane V k x) := by
  intro x y same
  obtain ⟨i,eq,e⟩ := adjacent_support same hk hz
  have ne : (k : Int) ≠ 0 := by omega
  simp only [plane,e,eq,Int.add_mul_ediv_right _ _ ne]
  omega

end Arena.Finite
