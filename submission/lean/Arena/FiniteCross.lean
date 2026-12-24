import Arena.PointCross

/-! A planar crossing lemma in the infinite square lattice.
For a path from x to z the horizontal flux, integrated upwards, vanishes
below the path and equals one above it between the endpoint columns.
This argument imposes no simplicity or monotonicity on the paths. -/

namespace Arena.Finite

open Arena.Point

variable {P Q : Site → Prop} {x y z : Site}

private def tag (x t : Site) : Int :=
  if t.1 = x.1 ∧ x.2 ≤ t.2 then 1 else 0
private def past (x t : Site) : Int :=
  if x.1 ≤ t.1 then 1 else 0

private structure Passage (P : Site → Prop) (x z : Site) (H : Site → Int) : Prop where
  west : ∀ t, ¬ P t → H t - H (W t) = tag x t - tag z t
  south : ∀ t, ¬ P t → H t = H (S t)
  below : ∃ a : Int, ∀ t : Site, t.2 < a → H t = 0
  above : ∃ b : Int, ∀ t : Site, b < t.2 → H t = past x t - past z t

private theorem tag_north {t : Site} (hx : P x) (ht : ¬ P t) :
    tag x t = tag (N x) t := by
  have ne : ¬ (t.1 = x.1 ∧ t.2 = x.2) := fun e => ht ((Prod.ext e.1 e.2).symm ▸ hx)
  unfold tag
  split <;> split <;> simp only [N] at * <;> omega

private theorem east (hx : P x) : Passage P x (E x) (tag x) where
  west t _ := by
    have e : tag x (W t) = tag (E x) t := by
      unfold tag
      split <;> split <;> simp only [W,E] at * <;> omega
    rw [e]
  south t ht := by
    have e : tag (N x) t = tag x (S t) := by
      unfold tag
      split <;> split <;> simp only [N,S] at * <;> omega
    exact (tag_north hx ht).trans e
  below := ⟨x.2, fun _ _ => by unfold tag; split <;> omega⟩
  above := ⟨x.2, fun _ _ => by
    unfold tag past
    split <;> split <;> split <;> simp only [E] at * <;> omega⟩

private theorem north (hx : P x) : Passage P x (N x) (fun _ => 0) where
  west _ ht := by rw [tag_north hx ht]; omega
  south _ _ := rfl
  below := ⟨0,fun _ _ => rfl⟩
  above := ⟨0,fun _ _ => by simp only [past,N]; omega⟩

private theorem Passage.flip {H : Site → Int} (a : Passage P x y H) :
    Passage P y x (fun t => -H t) where
  west t ht := by have := a.west t ht; omega
  south t ht := by rw [a.south t ht]
  below := by
    obtain ⟨u,h⟩ := a.below
    exact ⟨u,fun t ht => by rw [h t ht]; rfl⟩
  above := by
    obtain ⟨u,h⟩ := a.above
    exact ⟨u,fun t ht => by rw [h t ht]; omega⟩

private theorem Passage.append {H K : Site → Int} (a : Passage P x y H) (b : Passage P y z K) :
    Passage P x z (fun t => H t + K t) where
  west t ht := by have := a.west t ht; have := b.west t ht; omega
  south t ht := by rw [a.south t ht,b.south t ht]
  below := by
    obtain ⟨u,h⟩ := a.below
    obtain ⟨v,k⟩ := b.below
    exact ⟨min u v,fun t ht => by rw [h t (by omega),k t (by omega)]; rfl⟩
  above := by
    obtain ⟨u,h⟩ := a.above
    obtain ⟨v,k⟩ := b.above
    exact ⟨max u v,fun t ht => by rw [h t (by omega),k t (by omega)]; omega⟩

private theorem edge (hx : P x) (hy : P y) (e : Adj x y) : ∃ H, Passage P x y H := by
  rcases e with rfl|rfl|rfl|rfl
  · exact ⟨_,east hx⟩
  · exact ⟨_,by simpa [E,W] using (east hy).flip⟩
  · exact ⟨_,north hx⟩
  · exact ⟨_,by simpa [S,N] using (north hy).flip⟩

private theorem path (a : Reach P x y) : ∃ H, Passage P x y H := by
  induction a with
  | base _ =>
    exact ⟨fun _ => 0, by
      exact ⟨by simp, by simp, ⟨0,by simp⟩, ⟨0,by simp⟩⟩⟩
  | step a e h ih =>
    obtain ⟨H,d⟩ := ih
    obtain ⟨K,d'⟩ := edge a.finish h e
    exact ⟨_,d.append d'⟩

/-- A vertical barrier between endpoint columns separates the endpoints.
The barrier may be supplied by a different path for every pair of rows. -/
theorem crossing (a : Reach P x z) (away : ∀ w, Q w → ¬ P w)
    (between : ∀ w, Q w → x.1 < w.1 ∧ w.1 < z.1)
    (span : ∀ i j : Int, ∃ l h : Site, l.2 < i ∧ j < h.2 ∧ Reach Q l h) : False := by
  obtain ⟨H,d⟩ := path a
  obtain ⟨i,lo⟩ := d.below
  obtain ⟨j,hi⟩ := d.above
  obtain ⟨l,h,sl,sh,p⟩ := span i j
  have westH (t : Site) (ht : Q t) : H t = H (W t) := by
    have b := between t ht
    have g := d.west t (away t ht)
    simp only [tag,show t.1 ≠ x.1 by omega,show t.1 ≠ z.1 by omega,false_and,↓reduceIte] at g
    omega
  have eq := p.constant H (by
    intro t u ht hu e
    rcases e with rfl | rfl | rfl | rfl
    · simpa [W,E] using (westH (E t) hu).symm
    · exact westH t ht
    · simpa [S,N] using (d.south (N t) (away _ hu)).symm
    · exact d.south t (away _ ht))
  have b := between h p.finish
  rw [lo l sl,hi h sh] at eq
  unfold past at eq
  split at eq <;> split at eq <;> omega

theorem swapReach (a : Reach P x z) :
    Reach (fun t => P (t.2,t.1)) (x.2,x.1) (z.2,z.1) := by
  induction a with
  | base h => exact .base h
  | step a e h ih =>
    refine ih.step ?_ h
    rcases e with rfl|rfl|rfl|rfl
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr rfl))
    · exact .inl rfl
    · exact .inr (.inl rfl)

end Arena.Finite
