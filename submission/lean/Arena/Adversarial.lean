import Arena.Effective
import Arena.Envelope

/-!
Two exact adversarial examples for the high-background classifier.
Both tables have a height-three site in each row and column, both contain
a zero, and their correct answers are opposite. Neither constant fallback
at `none` meets the decision specification.
-/

namespace Arena.Adversarial

def checker : Input := (1,1,[[3,0],[0,3]])
def holes : Input := (1,1,[[0,3],[3,3]])

theorem checker_none : classifyHigh checker = none := by decide
theorem holes_none : classifyHigh holes = none := by decide

private theorem residue_two (z : Int) :
    (z % 2 = 0 ∧ residue z 2 = 0) ∨ (z % 2 = 1 ∧ residue z 2 = 1) := by
  unfold residue
  omega

private theorem checker_eval (i j : Int) :
    background checker (i,j) = if i % 2 = j % 2 then 3 else 0 := by
  change (([[3,0],[0,3]].getD (residue i 2) []).getD (residue j 2) 0) % 4 = _
  rcases residue_two i with ⟨hi,ei⟩ | ⟨hi,ei⟩ <;>
    rcases residue_two j with ⟨hj,ej⟩ | ⟨hj,ej⟩ <;>
    rw [hi,hj,ei,ej] <;> decide

private theorem holes_eval (i j : Int) :
    background holes (i,j) = if i % 2 = 0 ∧ j % 2 = 0 then 0 else 3 := by
  change (([[0,3],[3,3]].getD (residue i 2) []).getD (residue j 2) 0) % 4 = _
  rcases residue_two i with ⟨hi,ei⟩ | ⟨hi,ei⟩ <;>
    rcases residue_two j with ⟨hj,ej⟩ | ⟨hj,ej⟩ <;>
    rw [hi,hj,ei,ej] <;> decide

/-- At the even-even class the corrected height is -1. This is a legitimate
stabilizer inequality even though that signed height is unphysical. -/
def correction : Field := fun x => if x.1 % 2 = 0 ∧ x.2 % 2 = 0 then 1 else 0

private theorem checker_bound (i j : Int) :
    background checker (i,j) + incoming correction (i,j) ≤
      4 * correction (i,j) + (if j % 2 = 0 then 2 else 3) := by
  rw [checker_eval]
  simp only [incoming,correction,E,W,N,S]
  have ip : (i + 1) % 2 = 1 - i % 2 := by omega
  have im : (i - 1) % 2 = 1 - i % 2 := by omega
  have jp : (j + 1) % 2 = 1 - j % 2 := by omega
  have jm : (j - 1) % 2 = 1 - j % 2 := by omega
  simp only [ip,im,jp,jm]
  rcases residue_two i with ⟨hi,_⟩ | ⟨hi,_⟩ <;>
    rcases residue_two j with ⟨hj,_⟩ | ⟨hj,_⟩ <;> simp only [hi,hj] <;> decide

theorem checker_stable : Stabilizer (background checker) correction := by
  rintro ⟨i,j⟩
  have := checker_bound i j
  split at this <;> omega

theorem checker_spare : SpareRows (background checker) correction := by
  intro r
  let z := r + 2 - r % 2
  have hz : z % 2 = 0 := by unfold z; omega
  refine ⟨z,by unfold z; omega,fun i => ?_⟩
  simpa only [ite_eq_left hz] using checker_bound i z

theorem checker_no : ¬ Explosive (background checker) := by
  rintro ⟨m,_,ex⟩
  obtain ⟨v, _, _, _, _, _, hs⟩ := checker_spare.stabilize checker_stable m
  exact no_explosion_iff.mpr ⟨_,hs⟩ ex

private theorem hot {v : Field} (hv : Stabilizer (background holes) v)
    (i j : Int) (line : i % 2 = 1 ∨ j % 2 = 1)
    (near : 0 < v (i+1,j) ∨ 0 < v (i-1,j) ∨ 0 < v (i,j+1) ∨ 0 < v (i,j-1)) :
    0 < v (i,j) := by
  have h := hv (i,j)
  rw [holes_eval,ite_eq_right (by omega)] at h
  simp only [incoming,E,W,N,S] at h
  omega

private theorem row {v : Field} (hv : Stabilizer (background holes) v)
    (j : Int) (odd : j % 2 = 1) (i : Int) (h : 0 < v (i,j)) (k : Int) : 0 < v (k,j) := by
  apply site_induction (fun x => 0 < v (x.1,j)) (a:=(i,j)) h _ (k,j)
  intro x hx
  refine ⟨hot hv (x.1+1) j (.inr odd) ?_,hot hv (x.1-1) j (.inr odd) ?_,hx,hx⟩
  · exact .inr (.inl (by simpa using hx))
  · exact .inl (by simpa using hx)

private theorem col {v : Field} (hv : Stabilizer (background holes) v)
    (i : Int) (odd : i % 2 = 1) (j : Int) (h : 0 < v (i,j)) (k : Int) : 0 < v (i,k) := by
  apply site_induction (fun x => 0 < v (i,x.2)) (a:=(i,j)) h _ (i,k)
  intro x hx
  refine ⟨hx,hx,hot hv i (x.2+1) (.inl odd) ?_,hot hv i (x.2-1) (.inl odd) ?_⟩
  · exact .inr (.inr (.inr (by simpa using hx)))
  · exact .inr (.inr (.inl (by simpa using hx)))

/-- Four extra chips at the zero residue reach both families of odd lines.
The remaining zero sites receive a chip from each of their neighbours. -/
theorem holes_four : Explodes (add (background holes) O 4) := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨v,hv⟩ := odometer_of_not_explodes hn
  have origin : 0 < v (0,0) := by
    have := hv.1 O
    simp only [add, O, ite_true] at this
    omega
  have stable : Stabilizer (background holes) v := by
    intro x
    have := hv.1 x
    unfold add at this
    omega
  have seed : 0 < v (0,1) := hot stable 0 1 (.inr rfl) (.inr (.inr (.inr origin)))
  have across (i : Int) := row stable 1 rfl 0 seed i
  have up (i : Int) (hi : i % 2 = 1) (j : Int) := col stable i hi 1 (across i) j
  have side (i j : Int) (hj : j % 2 = 1) := row stable j hj 1 (up 1 rfl j) i
  obtain ⟨⟨i,j⟩,hz⟩ := hv.has_zero
  have ie : i % 2 = 0 := by
    by_contra he
    have := up i (by omega) j
    omega
  have je : j % 2 = 0 := by
    by_contra he
    have := side i j (by omega)
    omega
  have e := up (i+1) (by omega) j
  have w := up (i-1) (by omega) j
  have n := side i (j+1) (by omega)
  have s := side i (j-1) (by omega)
  have h := stable (i,j)
  simp only [incoming,E,W,N,S] at h
  omega

theorem holes_yes : Explosive (background holes) := ⟨4,by decide,holes_four⟩

/-- Either constant completion of the partial classifier fails, independently
of every resource bound or simulation. -/
theorem no_constant_fallback (r : Bool) : ¬ DecidesLevine (completeUsing (fun _ => r)) := by
  intro hc
  cases r with
  | false =>
    have h := (hc holes).mpr ((wordExplosive_iff _).mpr holes_yes)
    simp [completeUsing,holes_none] at h
  | true =>
    have h := (hc checker).mp (by simp [completeUsing,checker_none])
    exact checker_no ((wordExplosive_iff _).mp h)

theorem highBit_fails : ¬ DecidesLevine highBit := no_constant_fallback false

/-! ## Controls matched for the full group of periods, histogram and origin -/

/-- The two columns are indexed by x = 0,1. The unique entry of height one
marks the origin modulo the rectangle, ruling out hidden shorter periods. -/
def shielded : Input := (1,5,[[1,3,3,3,0,3],[3,3,3,3,3,0]])
def burning : Input := (1,5,[[1,3,0,3,0,3],[3,3,3,3,3,3]])

theorem shielded_none : classifyHigh shielded = none := by decide
theorem burning_none : classifyHigh burning = none := by decide

private def coord (i : Fin 2) (j : Fin 6) : Site := (i.val,j.val)

private theorem local_le {f g : Field} (hf : Axial f 2 6) (hg : Axial g 2 6)
    (test : ∀ i j, f (coord i j) ≤ g (coord i j)) (x : Site) : f x ≤ g x := by
  rw [← hf.reduce (by decide) (by decide) x, ← hg.reduce (by decide) (by decide) x]
  exact test ⟨_,residue_lt _ (by decide)⟩ ⟨_,residue_lt _ (by decide)⟩

private theorem holes_six : Axial (background holes) 2 6 := by
  intro x i j
  have h : Axial (background holes) 2 2 := background_axial holes
  have e := h x i (3*j)
  rw [show (3*j) * (↑(2:Nat):Int) = j * ↑(6:Nat) by omega] at e
  exact e

theorem burning_four : Explodes (add (background burning) O 4) := by
  have le : ∀ x, background holes x ≤ background burning x :=
    local_le holes_six (background_axial burning) (by decide)
  have aug : ∀ x, add (background holes) O 4 x ≤ add (background burning) O 4 x :=
    fun x => Nat.add_le_add_right (le x) _
  intro x k
  obtain ⟨t, h⟩ := holes_four x k
  exact ⟨t,Nat.le_trans h (count_le aug t x)⟩

/-- One row below the marked site a unit potential is charged to a three.
The horizontal pair has multiplicity two, and one vertical neighbour is the
marked one. This is a comparison potential, not an instruction to topple. -/
private def shield : Field := fun x =>
  if residue x.1 2 = 0 ∧ residue x.2 6 = 5 then 1 else 0
private def upper : Field := fun x => if residue x.2 6 = 5 then 2 else 3

private theorem res_add (a i : Int) (p : Nat) :
    residue (a + i * (p:Int)) p = residue a p := by
  simp only [residue,Int.add_mul_emod_self_right]

private theorem shield_axial : Axial shield 2 6 := by
  intro x i j
  simp only [shield,res_add]

private theorem upper_axial : Axial upper 2 6 := by
  intro x i j
  simp only [upper,res_add]

private theorem shield_bound (x : Site) :
    background shielded x + incoming shield x ≤ 4 * shield x + upper x := by
  have hb : Axial (background shielded) 2 6 := background_axial shielded
  have hc : Axial (incoming shield) 2 6 := by
    intro y i j
    let z : Site := (i*↑(2:Nat),j*↑(6:Nat))
    have hz : Period shield z := shield_axial.period i j
    change incoming shield (shift y z) = _
    rw [← shift_inc, show (fun w => shield (shift w z)) = shield from funext hz]
  apply local_le (f:=fun y => background shielded y + incoming shield y)
    (g:=fun y => 4 * shield y + upper y) _ _ _ x
  · intro y i j; simp only [hb y i j,hc y i j]
  · intro y i j; simp only [shield_axial y i j,upper_axial y i j]
  · decide

theorem shielded_no : ¬ Explosive (background shielded) := by
  have stable : Stabilizer (background shielded) shield := by
    intro x
    have := shield_bound x
    unfold upper at this
    split at this <;> omega
  have spare : SpareRows (background shielded) shield := by
    intro r
    let j := r + 6 - (r+1) % 6
    have hj : residue j 6 = 5 := by unfold residue j; omega
    refine ⟨j,by unfold j; omega,fun i => ?_⟩
    simpa only [upper, ite_eq_left hj] using shield_bound (i,j)
  rintro ⟨m,_,ex⟩
  obtain ⟨v, _, _, _, _, _, hs⟩ := spare.stabilize stable m
  exact no_explosion_iff.mpr ⟨_,hs⟩ ex

def lattice (z : Site) : Prop := residue z.1 2 = 0 ∧ residue z.2 6 = 0

private theorem marked_periods {b : Field} (per : Axial b 2 6)
    (one : b O = 1) (mark : ∀ i j, b (coord i j) = 1 → i.val = 0 ∧ j.val = 0) :
    Period b = lattice := by
  funext z
  apply propext
  constructor
  · intro h
    have target := h O
    rw [O_shift,one,← per.reduce (by decide) (by decide) z] at target
    exact mark ⟨_,residue_lt z.1 (by decide)⟩ ⟨_,residue_lt z.2 (by decide)⟩ target
  · rintro ⟨hx,hy⟩
    have hx' := residue_expand z.1 (show 0 < 2 by decide)
    have hy' := residue_expand z.2 (show 0 < 6 by decide)
    rw [hx] at hx'
    rw [hy] at hy'
    have hz : z = ((z.1 / 2) * ↑(2:Nat),(z.2 / 6) * ↑(6:Nat)) :=
      Prod.ext (by omega) (by omega)
    rw [hz]
    exact per.period _ _

theorem shielded_periods : Period (background shielded) = lattice :=
  marked_periods (background_axial shielded) (by decide) (by decide)

theorem burning_periods : Period (background burning) = lattice :=
  marked_periods (background_axial burning) (by decide) (by decide)

/-- Heights from decoded physical representatives, counted in order 0,1,2,3. -/
def histogram (a : Input) : List Nat :=
  let samples := (List.range (width a)).flatMap fun i =>
    (List.range (height a)).map fun j => background a (i,j)
  (List.range 4).map fun h => samples.count h

theorem shielded_profile :
    width shielded = 2 ∧ height shielded = 6 ∧ background shielded O = 1 ∧
    histogram shielded = [2,1,0,9] := by decide

theorem burning_profile :
    width burning = 2 ∧ height burning = 6 ∧ background burning O = 1 ∧
    histogram burning = [2,1,0,9] := by decide

/-- Even an arbitrary rule with the dimensions, origin, histogram and *all*
periods fails on the residual domain. The full input to Levine is richer. -/
theorem no_histogram_rule
    (d : Nat → Nat → Nat → List Nat → (Site → Prop) → Bool) :
    ¬ ∀ a : Input, classifyHigh a = none →
      (d (width a) (height a) (background a O) (histogram a) (Period (background a)) = true ↔
        WordExplosive (background a)) := by
  intro hd
  have yes := (hd burning burning_none).mpr
    ((wordExplosive_iff _).mpr ⟨4,by decide,burning_four⟩)
  have no := (hd shielded shielded_none).mp
  obtain ⟨u,v,w,t⟩ := burning_profile
  obtain ⟨i,j,k,l⟩ := shielded_profile
  rw [u,v,w,t,burning_periods] at yes
  rw [i,j,k,l,shielded_periods] at no
  exact shielded_no ((wordExplosive_iff _).mp (no yes))

end Arena.Adversarial
