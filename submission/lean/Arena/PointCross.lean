import Arena.Forts

/-!
Directed crossings on the rectangular torus. No simplicity hypothesis is
needed. For a lifted path, each eastward edge contributes an integer height
on its column of residues, and a westward edge contributes its negative.
The endpoint terms telescope. For a lifted loop the corrected height is
constant along every path off the original path and all its translates.
-/
namespace Arena.Point

inductive Reach (P : Site → Prop) (x : Site) : Site → Prop
  | base : P x → Reach P x x
  | step {y z : Site} : Reach P x y → Adj y z → P z → Reach P x z

def Periodic (P : Site → Prop) (p q : Nat) : Prop :=
  ∀ x i, P (moveBy p q i x) ↔ P x

variable {P Q : Site → Prop} {p q : Nat} {x y z i j : Site}

theorem Reach.start (a : Reach P x y) : P x := by
  induction a with
  | base h => exact h
  | step _ _ _ h => exact h

theorem Reach.finish (a : Reach P x y) : P y := by
  cases a with
  | base h => exact h
  | step _ _ h => exact h

theorem Reach.trans (a : Reach P x y) (b : Reach P y z) : Reach P x z := by
  induction b with
  | base _ => exact a
  | step _ e h ih => exact ih.step e h

theorem Reach.symm (a : Reach P x y) : Reach P y x := by
  induction a with
  | base h => exact .base h
  | step a e h ih => exact ((Reach.base h).step e.symm a.finish).trans ih

theorem Reach.mono (a : Reach P x y) (h : ∀ z, P z → Q z) : Reach Q x y := by
  induction a with
  | base h0 => exact .base (h _ h0)
  | step _ e hz ih => exact ih.step e (h _ hz)

theorem adj_move (e : Adj x y) (p q : Nat) (i : Site) :
    Adj (moveBy p q i x) (moveBy p q i y) := by
  rcases e with rfl|rfl|rfl|rfl
  · exact .inl (by apply Prod.ext <;> simp only [moveBy,E] <;> omega)
  · exact .inr (.inl (by apply Prod.ext <;> simp only [moveBy,W] <;> omega))
  · exact .inr (.inr (.inl (by apply Prod.ext <;> simp only [moveBy,N] <;> omega)))
  · exact .inr (.inr (.inr (by apply Prod.ext <;> simp only [moveBy,S] <;> omega)))

theorem Reach.move (a : Reach P x y) (per : Periodic P p q) (i : Site) :
    Reach P (moveBy p q i x) (moveBy p q i y) := by
  induction a with
  | base h => exact .base ((per _ i).mpr h)
  | step _ e h ih => exact ih.step (adj_move e _ _ _) ((per _ i).mpr h)

theorem Reach.constant {α : Type} (a : Reach P x y) (f : Site → α)
    (step : ∀ s t, P s → P t → Adj s t → f s = f t) : f x = f y := by
  induction a with
  | base _ => rfl
  | step a e h ih => exact ih.trans (step _ _ a.finish h e)

private def level (p : Nat) (a t : Int) := (t-a)/(p : Int)
private def hit (p : Nat) (a t : Int) := level p a t - level p (a+1) t
private def tag (p q : Nat) (x y : Site) := hit p x.1 y.1 * level q x.2 y.2

private theorem level_move (hp : 0 < p) (a t m : Int) :
    level p a (t + m*p) = level p a t + m := by
  unfold level
  rw [show t + m*(p : Int)-a = t-a+m*p by omega, Int.add_mul_ediv_right _ _ (by omega)]

private theorem level_start (hp : 0 < p) (a t m : Int) :
    level p (a + m*p) t = level p a t - m := by
  unfold level
  rw [show t-(a+m*(p : Int)) = t-a-m*p by omega, Int.sub_mul_ediv_right _ _ (by omega)]

private theorem level_back (p : Nat) (a t : Int) :
    level p a (t-1) = level p (a+1) t := by
  unfold level
  rw [show t-1-a = t-(a+1) by omega]

private theorem hit_pos (hp : 0 < p) (a t : Int) (ne : hit p a t ≠ 0) :
    ∃ k : Int, t = a + k*p := by
  have pos : (0 : Int) < p := by omega
  let k := (t-a)/(p : Int)
  have lower : k*p ≤ t-a := (Int.le_ediv_iff_mul_le pos).mp (Int.le_refl _)
  refine ⟨k,?_⟩
  apply Classical.byContradiction
  intro neq
  have strict : k ≤ (t-(a+1))/(p : Int) := (Int.le_ediv_iff_mul_le pos).mpr (by omega)
  have rev : (t-(a+1))/(p : Int) ≤ k := Int.ediv_le_ediv pos (by omega)
  apply ne
  exact Int.sub_eq_zero.mpr (Int.le_antisymm strict rev)

private theorem hit_move (hp : 0 < p) (a t m : Int) :
    hit p a (t + m*p) = hit p a t := by
  simp only [hit,level_move hp,Int.add_sub_add_right]

private theorem hit_start (hp : 0 < p) (a t m : Int) :
    hit p (a + m*p) t = hit p a t := by
  simp only [hit,show a+m*(p : Int)+1 = a+1+m*p by omega, level_start hp]
  omega

private theorem tag_y (hp : 0 < p) (hq : 0 < q) (per : Periodic P p q)
    (hx : P x) (hy : ¬ P y) : tag p q x y = tag p q (N x) y := by
  by_cases a : hit p x.1 y.1 = 0
  · simp [tag,N,a]
  have b : hit q x.2 y.2 = 0 := by
    apply Classical.byContradiction
    intro ne
    obtain ⟨l,h⟩ := hit_pos hp _ _ a
    obtain ⟨r,k⟩ := hit_pos hq _ _ ne
    apply hy
    rw [show y = moveBy p q (l,r) x from Prod.ext h k]
    exact (per _ _).mpr hx
  simp only [tag,N,Int.sub_eq_zero.mp b]

private structure Passage (P : Site → Prop) (p q : Nat) (x z : Site)
    (H : Site → Int) : Prop where
  move : ∀ y i, H (moveBy p q i y) =
      H y + i.2 * (level p x.1 y.1 - level p z.1 y.1)
  west : ∀ y, ¬ P y → H y - H (W y) = tag p q x y - tag p q z y
  south : ∀ y, ¬ P y → H y = H (S y)

private theorem passage_east (hp : 0 < p) (hq : 0 < q) (per : Periodic P p q) (hx : P x) :
    Passage P p q x (E x) (tag p q x) where
  move t l := by
    simp only [tag,E,moveBy,hit_move hp,level_move hq,Int.mul_add]
    rw [Int.mul_comm (hit p x.1 t.1) l.2]
    rfl
  west t _ := by
    have e : hit p x.1 (t.1-1) = hit p (x.1+1) t.1 := by simp only [hit,level_back]
    simp only [tag,W,E,e]
  south t ht := by
    rw [tag_y hp hq per hx ht]
    simp only [tag,S,N,level_back]

private theorem passage_north (hp : 0 < p) (hq : 0 < q) (per : Periodic P p q) (hx : P x) :
    Passage P p q x (N x) (fun _ => 0) where
  move _ _ := by simp [N]
  west t ht := by rw [tag_y hp hq per hx ht]; simp
  south _ _ := rfl

private theorem Passage.flip {H : Site → Int} (a : Passage P p q x y H) :
    Passage P p q y x (fun t => -H t) where
  move t l := by simp only [a.move, Int.mul_sub]; omega
  west t ht := by have := a.west t ht; omega
  south t ht := by rw [a.south t ht]

private theorem Passage.append {H K : Site → Int}
    (a : Passage P p q x y H) (b : Passage P p q y z K) :
    Passage P p q x z (fun t => H t + K t) where
  move t l := by simp only [a.move,b.move,Int.mul_sub]; omega
  west t ht := by have := a.west t ht; have := b.west t ht; omega
  south t ht := by rw [a.south t ht,b.south t ht]

private theorem passage_adj (hp : 0 < p) (hq : 0 < q) (per : Periodic P p q)
    (e : Adj x y) (hx : P x) (hy : P y) : ∃ H, Passage P p q x y H := by
  rcases e with rfl|rfl|rfl|rfl
  · exact ⟨_,passage_east hp hq per hx⟩
  · exact ⟨_,by simpa [E,W] using (passage_east hp hq per hy).flip⟩
  · exact ⟨_,passage_north hp hq per hx⟩
  · exact ⟨_,by simpa [S,N] using (passage_north hp hq per hy).flip⟩

private theorem passage_walk (hp : 0 < p) (hq : 0 < q) (per : Periodic P p q)
    (a : Reach P x y) : ∃ H, Passage P p q x y H := by
  induction a with
  | base _ =>
    exact ⟨fun _ => 0, ⟨by simp,by simp,by simp⟩⟩
  | step a e h ih =>
    obtain ⟨H,d⟩ := ih
    obtain ⟨K,d'⟩ := passage_adj hp hq per e a.finish h
    exact ⟨_,d.append d'⟩

/-- An integral height with the intersection increment of a projected loop.
Off the loop and all its translates this height is locally constant. -/
theorem crossing_height (hp : 0 < p) (hq : 0 < q) (per : Periodic P p q)
    (a : Reach P x (moveBy p q i x)) :
    ∃ K : Site → Int,
      (∀ y j, K (moveBy p q j y) = K y + determinant i j) ∧
      ∀ y z, ¬ P y → ¬ P z → Adj y z → K y = K z := by
  obtain ⟨H,d⟩ := passage_walk hp hq per a
  let K (y : Site) := H y - i.2 * level p x.1 y.1
  have west (t : Site) (ht : ¬ P t) : K t = K (W t) := by
    have e := d.west t ht
    simp only [tag,moveBy,hit_start hp,level_start hq, Int.mul_sub] at e
    unfold K
    simp only [W,level_back] at e ⊢
    rw [Int.mul_comm (hit p x.1 t.1) i.2,hit,Int.mul_sub] at e
    omega
  have south (t : Site) (ht : ¬ P t) : K t = K (S t) := by
    simp only [K,d.south t ht,S]
  refine ⟨K,?_,?_⟩
  · intro t j
    have e := d.move t j
    simp only [show (moveBy p q i x).1 = x.1 + i.1 * p from rfl,level_start hp,
      show level p x.1 t.1 - (level p x.1 t.1 - i.1) = i.1 by omega] at e
    unfold K
    rw [e]
    simp only [moveBy,level_move hp,determinant,Int.mul_add,Int.mul_comm j.2 i.1]
    omega
  · intro t u ht hu e
    rcases e with rfl|rfl|rfl|rfl
    · simpa [W,E] using (west (E t) hu).symm
    · exact west t ht
    · simpa [S,N] using (south (N t) hu).symm
    · exact south t ht

/-- Disjoint projected walks have zero determinant of period indices.
Only the set of sites supporting the first walk has to be periodic. -/
theorem crossing (hp : 0 < p) (hq : 0 < q) (per : Periodic P p q)
    (apart : ∀ z, P z → Q z → False)
    (a : Reach P x (moveBy p q i x)) (b : Reach Q y (moveBy p q j y)) :
    determinant i j = 0 := by
  obtain ⟨K,inc,cst⟩ := crossing_height hp hq per a
  have e := b.constant K (fun t u ht hu => cst t u (fun h => apart t h ht) (fun h => apart u h hu))
  rw [inc] at e
  omega

end Arena.Point
