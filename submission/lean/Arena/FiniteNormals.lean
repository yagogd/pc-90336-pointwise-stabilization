import Arena.PointSeed
import Arena.TiltEdges

/-! A positive supporting normal can be replaced by a small integral
normal without losing any nonpositive short-loop inequalities. The proof
rotates along a direction perpendicular to the objective until the first
equality, computed by a minimum ratio on a finite set. -/

namespace Arena.Finite

open Slope

variable {B : Nat} {n m u : Site}

private theorem axis_hit (hB : 0 < B) (pos : 0 < projection n u) :
    ∃ z ∈ fortSquare B, projection n z ≤ 0 ∧ projection (turn u) z ≠ 0 := by
  by_cases hu : u.2 = 0
  · have ne : u.1 ≠ 0 := by intro h; simp [projection,h,hu] at pos
    by_cases h : n.2 ≤ 0
    · exact ⟨(0,1),(mem_fortSquare _ _).mpr (by simp; omega),
        by simp [projection,h],by simp [projection,turn,ne]⟩
    · exact ⟨(0,-1),(mem_fortSquare _ _).mpr (by simp; omega),
        by simp [projection]; omega,by simp [projection,turn,ne]⟩
  · by_cases h : n.1 ≤ 0
    · exact ⟨(1,0),(mem_fortSquare _ _).mpr (by simp; omega),
        by simp [projection,h],by simp [projection,turn,hu]⟩
    · exact ⟨(-1,0),(mem_fortSquare _ _).mpr (by simp; omega),
        by simp [projection]; omega,by simp [projection,turn,hu]⟩

private theorem rotation (n u p q : Site) (a : Int) :
    projection n u * projection (times (-a) (turn p)) q =
      projection (times a (turn u)) p * projection n q -
      projection n p * projection (times a (turn u)) q := by
  simp only [projection,times,turn]
  grind

/-- Select a small normal retaining positivity on a given displacement
and every nonpositive constraint from the finite square. -/
theorem small_normal (hB : 0 < B) (pos : 0 < projection n u) :
    ∃ m ∈ fortSquare B, 0 < projection m u ∧
      ∀ q ∈ fortSquare B, projection n q ≤ 0 → projection m q ≤ 0 := by
  obtain ⟨z,mz,nz,dz⟩ := axis_hit hB pos
  have sig : ∃ a : Int, (a = 1 ∨ a = -1) ∧ 0 < projection (times a (turn u)) z := by
    by_cases hp : 0 < projection (turn u) z
    · exact ⟨1,.inl rfl,by rwa [times_one]⟩
    · refine ⟨-1,.inr rfl,?_⟩
      change 0 < dot (times (-1) (turn u)) z
      rw [dot_left,Int.neg_mul,Int.one_mul]
      change 0 < -projection (turn u) z
      omega
  obtain ⟨a,sign,hz⟩ := sig
  let w := times a (turn u)
  let P (p : Site) := projection n p ≤ 0 ∧ 0 < projection w p
  obtain ⟨p,mp,⟨np,wp⟩,least⟩ := fraction_min P (fun z => -projection n z) (projection w)
    (fortSquare B) (fun _ _ h => h.2) ⟨z,mz,nz,hz⟩
  let m := times (-a) (turn p)
  have mm : m ∈ fortSquare B := by
    obtain ⟨px,py⟩ := (mem_fortSquare _ _).mp mp
    apply (mem_fortSquare _ _).mpr
    rcases sign with rfl|rfl <;> simp [m,times,turn,px,py]
  have good : projection m u = projection w p := by
    simp only [m,w,projection,times,turn]
    grind
  refine ⟨m,mm,by rwa [good],?_⟩
  intro q mq nq
  apply Int.le_of_mul_le_mul_left _ pos
  rw [Int.mul_zero]
  have id : projection n u * projection m q =
      projection w p * projection n q - projection n p * projection w q := rotation n u p q a
  rw [id]
  by_cases high : 0 < projection w q
  · have le := least q mq ⟨nq,high⟩
    rw [Int.neg_mul,Int.neg_mul,Int.mul_comm (projection n q)] at le
    omega
  · have one := Int.mul_nonneg (Int.le_of_lt wp) (show 0 ≤ -projection n q by omega)
    have two := Int.mul_nonneg (show 0 ≤ -projection n p by omega)
      (show 0 ≤ -projection w q by omega)
    rw [Int.mul_neg] at one
    rw [Int.neg_mul_neg] at two
    omega

open Alt

/-- Transport the whole old domain of a slow offer. A missed state
would start a short loop that is simultaneously nonpositive and positive. -/
theorem slow_transport {I E : Type} {g : Game I E} {j : I → E → Site}
    {A : I → Prop} {v : I → Int} (cost : ∀ i e, radius (j i e) ≤ 1)
    (size : g.states.length ≤ B)
    (compat : ∀ q ∈ fortSquare B, projection n q ≤ 0 → projection m q ≤ 0)
    (slow : g.slow A (score j n) v) :
    ∃ (Y : I → Prop) (p : I → Int), (∀ i, A i → Y i) ∧ g.slow Y (score j m) p := by
  obtain ⟨Y,p,r,ok,fast⟩ := g.scalar (score j m)
  refine ⟨Y,p,?_,ok⟩
  intro i hi
  apply Classical.byContradiction
  intro miss
  let R (i : I) (e : E) := score j n i e + v (g.next i e) ≤ v i ∧
    r i < (g.scale : Int) * score j m i e + r (g.next i e)
  have step (i : I) (h : A i ∧ ¬Y i) : ∃ e, (A (g.next i e) ∧ ¬Y (g.next i e)) ∧ R i e := by
    obtain ⟨e,⟨ha,le⟩,hy,lt⟩ := fast i h.2 _ (slow i h.1)
    exact ⟨e,⟨ha,hy⟩,le,lt⟩
  obtain ⟨x,l,z,hl,bound,walk⟩ := g.loop j R (fun y => A y ∧ ¬Y y) ⟨i,hi,miss⟩ step
  have low := walk.nonpos v n (fun _ _ h => h.1)
  have high := walk.pos r m (show 0 < (g.scale : Int) by unfold Game.scale; omega)
    hl (fun _ _ h => h.2)
  have rad := walk.radius cost
  have mem : z ∈ fortSquare B := by
    unfold radius at rad
    apply (mem_fortSquare _ _).mpr
    omega
  exact Int.not_le_of_gt high (compat z mem low)

end Arena.Finite
