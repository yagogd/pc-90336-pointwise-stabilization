import Arena.AltRates

/-! A common rational derivative and offsets, with exact comparisons on
every requested translate. Only finitely many columns are inspected for
each width. -/
namespace Arena.Alt.Face
open Arena.Slope

variable {f : Face} {b : Field} {D W w : Nat}

structure Match (c : f.Rates b D) (A : f.Columns b D W w) where
  d : Int
  a : Int
  den : 0 < d
  lo : d*f.lo < a
  hi : a < d*f.hi
  base : f.Row → Int
  pos : f.Row → Int
  window : ∀ i, (pos i).natAbs + w ≤ W
  cmp : ∀ i j (t : Int), t.natAbs ≤ w →
    d*(A.values j (pos i+t) - A.values i (pos i)) ≤ a*t + base j - base i
  rate : ∀ x, f.m = 0 →
    A.V true x (pos (f.row true x)) = A.lower x (pos (f.row true x)) →
    d*c.left ≤ c.den*a ∧ c.den*a ≤ d*c.right

def parameters (g : Face) : List (Option g.Row) := none :: g.rows.map some

private theorem approximation (A : f.Columns b D W w) {R : Nat} {N : Int}
    (hN : 0 < N) (hr : 0 < R) (s o : Int) (y : f.Row → Int) :
    ∃ (d a : Int) (u : f.Row → Int), 0 < d ∧ d ≤ ↑(R^f.parameters.length) ∧
      Near N R d s a ∧ ∀ i, Near N R d (A.residual N s o i (y i)) (u i) := by
  let L : Option f.Row → Int := fun i =>
    match i with
    | none => s
    | some j => A.residual N s o j (y j)
  obtain ⟨d,u,hd,h,near⟩ := approximate f.parameters L hN hr
  refine ⟨d,u none,fun i => u (some i),hd,h,near none (by simp [parameters]),?_⟩
  intro i
  exact near (some i) (by simp [parameters,rows_mem])

private theorem residual_diff (A : f.Columns b D W w) (N s o y t : Int) (i j : f.Row) :
    A.residual N s o j (y+t) =
      N*(A.values j (o+y+t)-A.values i (o+y))-s*t+A.residual N s o i y := by
  simp only [Columns.residual,Int.add_assoc]
  grind

set_option maxHeartbeats 800000 in
private theorem choose_match (c : f.Rates b D) (A : f.Columns b D W w)
    {B R P κ F r : Nat} {N s o : Int}
    (bound : RateTest c B) (hR : w+3 ≤ R) (hκ : 2*κ ≤ R) (hk : 2*c.den ≤ (R:Int))
    (hf : R^f.parameters.length ≤ F) (hp : R*F ≤ P)
    (hr : w ≤ r) (big : 2*F*(B+c.den.natAbs) < r)
    (inW : o.natAbs + plateauLength f.rows (f.heightBound D) P * r ≤ W)
    (hs : f.Support (A.U O) (plateauLength f.rows (f.heightBound D) P * r) 1 κ N s o) :
    Nonempty (Match c A) := by
  have hn := hs.1
  obtain ⟨mn,mx⟩ := A.residual_bounds hs
  obtain ⟨z,hw,pick⟩ := plateau f.rows (f.heightBound D) P r hn (A.residual N s o) mn mx
  obtain ⟨y,hy⟩ := Classical.axiomOfChoice (fun i => pick i (f.rows_mem i))
  obtain ⟨d,a,u,hd,fd,near,near'⟩ := approximation A hn (show 0 < R by omega) s o y
  have le : d ≤ (F:Int) := by omega
  have hp' : (R:Int)*d ≤ P := by
    have := Int.mul_le_mul_of_nonneg_left le (Int.natCast_nonneg R)
    rw [← Int.natCast_mul] at this
    omega
  have hr' : 0 < (r:Int) := by omega
  have big' : 2*d*(B+c.den) < (r:Int) := by
    have cpos := c.den_pos
    have aux := Int.mul_le_mul_of_nonneg_right (show 2*d ≤ 2*(F:Int) by omega)
      (show 0 ≤ (B:Int)+c.den by omega)
    rw [show (B:Int)+c.den = ↑(B+c.den.natAbs) by omega,
      show 2*(F:Int)=↑(2*F) by omega,←Int.natCast_mul] at aux
    rw [show (B:Int)+c.den = ↑(B+c.den.natAbs) by omega]
    omega
  have guard : 2*(κ:Int) ≤ R := by omega
  have lo := Snap.interior hn hd (by omega : 0 ≤ 2*(κ:Int)) guard near hs.2.1
  have ht := hs.2.2.1
  rw [show N*f.hi-s = -s-N*(-f.hi) by grind] at ht
  have hi := Snap.interior hn hd (by omega : 0 ≤ 2*(κ:Int)) guard (Snap.flip near) ht
  rw [Int.mul_neg] at hi
  refine ⟨⟨d,a,hd,lo,by omega,u,fun i => o+y i,?_,?_,?_⟩⟩
  · intro i
    have := (hy i).1
    omega
  · intro i j t ht
    have := (hy i).1
    have upper := (hy j).2 (y i+t) (by omega)
    rw [residual_diff A N s o (y i) t i j] at upper
    exact Snap.exchange hn hd (by omega : -(w:Int) ≤ t ∧ t ≤ w) (by omega)
      hp' near (near' i) (near' j) upper
  · intro x hm eq
    apply A.rates_of_shadow bound hn hd hk near hr' big' hm x eq
    intro t ht ht'
    let i := f.row true x
    have := (hy i).1
    have u := (hy i).2 (y i+t) (by omega)
    rw [residual_diff A N s o (y i) t i i,Int.add_sub_cancel] at u
    have hp0 : 1 ≤ (P:Int) := by
      have := Int.mul_pos (show (0:Int) < R by omega) hd
      omega
    have u' := Snap.contract hn (by decide : (0:Int) ≤ 1) hp0 u
    rw [Int.one_mul] at u'
    unfold i at u'
    rw [Columns.values_row,Columns.values_row] at u'
    exact u'

theorem matched (c : f.Rates b D) {C κ : Nat} (per : Axial b f.p f.q)
    (drop : f.Falls b D C κ) (w : Nat) :
    ∃ (W : Nat) (A : f.Columns b D W w), Nonempty (Match c A) := by
  obtain ⟨B,hB⟩ := rate_test c
  let R := w + 3 + 2*κ + 2*c.den.natAbs
  let F := R^f.parameters.length
  let P := R*F
  let r := w + 2*F*(B+c.den.natAbs) + 1
  obtain ⟨W,A,_,_,_,hw,hs⟩ := column_support per drop
    (plateauLength f.rows (f.heightBound D) P*r) 1 w
  refine ⟨W,A,choose_match (F:=F) (R:=R) c A hB ?_ ?_ ?_ (Nat.le_refl _) (Nat.le_refl _)
    ?_ ?_ hw hs⟩
  · unfold R; omega
  · unfold R; omega
  · unfold R; omega
  · unfold r; omega
  · unfold r; omega

end Arena.Alt.Face
