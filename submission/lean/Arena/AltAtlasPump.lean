import Arena.AltAtlasCut
import Arena.PointSink

/-! Repeated sections exist by boundedness and lattice periodicity.
The resulting period is not required to be primitive. -/
namespace Arena.Alt
open Arena.Point Arena.Slope

variable {b u g : Field} {X n : Site} {p q K B : Nat} {ns S : List Site}

theorem repeat_patch (bound : ∀ x, u x ≤ K) (z : Nat → Site) (R : Nat) :
    ∃ i j, i < j ∧ ∀ x, radius x ≤ R → u (shift x (z i)) = u (shift x (z j)) := by
  obtain ⟨tab,h⟩ := Classical.axiomOfChoice (fun i =>
    table_exists (fun x => u (shift x (z i))) K (fortSquare R))
  obtain ⟨i,j,lt,_,eq⟩ := finite_repeat (labelTables K (fortSquare R)) tab (fun i => (h i).1)
  refine ⟨i,j,lt,?_⟩
  intro x hx
  have a := (h i).2 x (radius_mem hx)
  have d := (h j).2 x (radius_mem hx)
  rw [eq] at a
  simpa only [Nat.min_eq_left (bound _)] using a.symm.trans d

theorem repeated_seam (hp : 0 < p) (hq : 0 < q) (per : Axial b p q)
    (bound : ∀ x, u x ≤ K) (nx : X ≠ O) (orth : projection n X = 0)
    (det : determinant n X ≠ 0) (W M : Nat) :
    ∃ (T : Int) (k : Nat), M ≤ T ∧ 0 < k ∧ Period b (times k X) ∧
      ∀ x, (projection n x).natAbs ≤ W → (projection X x-T).natAbs ≤ radius X →
      u x = u (shift x (times k X)) := by
  let l (i : Nat) := (M+i)*(p*q)
  let z (i : Nat) := times (l i) X
  obtain ⟨i,j,lt,same⟩ := repeat_patch bound z ((radius n+radius X)*(W+radius X))
  let k := (j-i)*(p*q)
  have rel : l j = l i + k := by
    unfold l k
    rw [← Nat.add_mul]
    congr 1
    omega
  have pos : 0 < k := Nat.mul_pos (by omega) (Nat.mul_pos hp hq)
  have si : M ≤ l i := by
    have := Nat.mul_le_mul_left (M+i) (Nat.mul_pos hp hq)
    rw [Nat.mul_one] at this
    unfold l
    omega
  have inc : projection X (z i) = (l i : Int) * projection X X := projection_sc .. 
  refine ⟨projection X (z i),k,?_,pos,?_,?_⟩
  · have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ projection X X by
      have := self_pos nx; omega) (Int.natCast_nonneg (l i))
    rw [Int.mul_one] at this
    omega
  · have a : times k X = ((((j-i:Nat):Int)*q*X.1)*p,(((j-i:Nat):Int)*p*X.2)*q) := by
      simp only [k,times,Int.natCast_mul,Prod.ext_iff]
      grind
    rw [a]
    exact per.period _ _
  · intro x hn hx
    let y := vec (z i) x
    have near : NearBox n X (W+radius X) y := by
      have h : projection n y = projection n x := by
        change dot n (vec _ _) = dot n _
        change dot n X = 0 at orth
        rw [dot_vec,show dot n (z i) = 0 by unfold z; rw [dot_times,orth,Int.mul_zero],Int.sub_zero]
      have g : projection X y = projection X x - projection X (z i) := dot_vec ..
      unfold NearBox
      rw [h,g]
      omega
    have a := same y (NearBox.radius_bound det near)
    have back : shift y (z i) = x := by rw [shift_comm]; exact plus_vec ..
    have more : z j = shift (z i) (times k X) := by
      unfold z
      rw [rel,Int.natCast_add,times_add]
    rwa [more,← shift_assoc,back] at a

def Tail (u : Field) (n X : Site) (B T k : Nat) : Prop :=
  ∀ x, (projection n x).natAbs ≤ B → T ≤ projection X x → u x = u (shift x (times k X))

theorem strip_period (hp : 0 < p) (hq : 0 < q) (per : Axial b p q)
    (least : LeastMajorant b g u) (bound : ∀ x, u x ≤ K) (support : ∀ x, g x ≠ 0 → x ∈ S)
    (sectors : Sectors ns B u) (thin : ThinList ns) (nx : X ≠ O) (orth : projection n X = 0)
    (det : determinant n X ≠ 0) :
    ∃ T k : Nat, 0 < k ∧ Tail u n X B T k := by
  obtain ⟨W,R,h,side⟩ := side_steps sectors thin n X nx orth
  obtain ⟨L,hl⟩ := bound_list (fun x => (projection X x).natAbs) S
  obtain ⟨T,k,high,pos,pd,seam⟩ := repeated_seam hp hq per bound nx orth det
    (W+radius n) (R+L+radius X+1)
  refine ⟨T.toNat,k,pos,?_⟩
  intro x a d
  have inc : 0 ≤ projection X (times k X) := by
    rw [show projection X (times k X) = _ from projection_sc X k X]
    exact Int.mul_nonneg (Int.natCast_nonneg k) (Int.le_of_lt (self_pos nx))
  have clear (z : Site) (hz : T ≤ projection X z) : g z = 0 := by
    apply Classical.byContradiction
    intro nz
    have := hl z (support z nz)
    omega
  apply tip_cut least pd inc clear seam _ (show Tip n X W T x from ⟨by omega,by omega⟩)
  intro z hz col
  exact side z (by omega) col k

#print axioms strip_period

end Arena.Alt
