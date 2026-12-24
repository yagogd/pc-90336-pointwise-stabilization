import Arena.AltTraceWalk

/-! Disjoint winding components cannot both visit the last row.
Extend one endpoint by two upward steps and the other by one. The
finite crossing lemma then applies, without any primitive-period
hypothesis on either component. -/
namespace Arena.Alt.Trace
open Arena.Point Arena.Slope

variable {P Q : Site → Prop} {x y X Y d e : Site} {M : Int}

theorem top_cross (a : Run P X Y x d) (b : Run Q X Y y e)
    (det : determinant Y X ≠ 0) (px : projection Y x = M) (qy : projection Y y = M)
    (p : ∀ z, P z → projection Y z ≤ M) (q : ∀ z, Q z → projection Y z ≤ M) :
    ∃ z, P z ∧ Q z := by
  have ny : Y ≠ O := by intro h; apply det; simp [h,determinant,O]
  have rev : determinant X (neg Y) ≠ 0 := by
    have eq : determinant X (neg Y) = determinant Y X := by
      simp only [determinant,neg]; grind
    rwa [eq]
  obtain ⟨v,near,up⟩ := ascending ny
  let s := shift y v
  have sy : projection Y s = M + projection Y v := by
    rw [show projection Y s = _ from projection_shift Y y v,qy]
  obtain ⟨L,far⟩ := b.east
  obtain ⟨l,hl,lx,_⟩ := a.west (min L (projection X s))
  obtain ⟨_,right⟩ := a.east
  obtain ⟨z,hz,zx,zy⟩ := right (projection X s + radius X + 2*(projection X v).natAbs)
  let u := shift z v
  let w := shift u v
  have uy : projection Y u = M + projection Y v := by
    rw [show projection Y u = _ from projection_shift Y z v,zy,px]
  have wy : projection Y w = M + projection Y v + projection Y v := by
    rw [show projection Y w = _ from projection_shift Y u v,uy]
  have ux : projection X s + radius X < projection X u := by
    rw [show projection X u = _ from projection_shift X z v]; omega
  have wx : projection X s + radius X < projection X w := by
    change projection X s + radius X < projection X (shift (shift z v) v)
    rw [projection_shift X (shift z v) v,projection_shift X z v]; omega
  let A (t : Site) := P t ∨ t = u ∨ t = w
  let B (t : Site) := (Q t ∧ L ≤ projection X t) ∨ t = s
  have hP : Reach A l w := by
    have k : Reach P l z := hl.symm.trans (hz.mono (fun _ h => h.1))
    have r : Reach A l u := .step (k.mono (fun _ h => .inl h))
      (adjacent_step near z) (.inr (.inl rfl))
    exact .step r (adjacent_step near u) (.inr (.inr rfl))
  obtain ⟨H,arc⟩ := Planar.finite_path hP X X
  obtain ⟨t,ht,tx,_⟩ := far H
  have hQ : Reach B s t :=
    (Reach.step (Reach.base (P:=B) (x:=s) (.inr rfl)) (adjacent_step near y).symm
      (.inl ht.start)).trans (ht.mono (fun _ h => .inl h))
  obtain ⟨r,⟨ar,_,_⟩,br⟩ := Planar.barrier rev arc hQ
    (by
      rintro i ⟨(hi|rfl|rfl),_,_⟩
      · right; rw [projection_neg,projection_neg]; have := p i hi; omega
      · left; omega
      · left; omega)
    (.inl (by rintro i ⟨_,hi,_⟩; omega))
    (by rintro i (⟨_,h⟩|rfl) <;> omega)
    (.inl (by
      intro i hi
      rw [projection_neg,projection_neg]
      rcases hi with ⟨h,_⟩|rfl
      · have := q i h; omega
      · omega))
  rcases ar with h|rfl|rfl
  · rcases br with ⟨j,_⟩|rfl
    · exact ⟨r,h,j⟩
    · have := p s h; omega
  · rcases br with ⟨j,_⟩|h
    · have := q u j; omega
    · rw [h] at ux; omega
  · rcases br with ⟨j,_⟩|h
    · have := q w j; omega
    · rw [h] at wx; omega

end Arena.Alt.Trace
