import Arena.PointComponents

/-!
A finite lattice separation lemma in arbitrary independent integral
coordinates. Count signed crossings of a ray by the difference of two
paths. On each product of two disjoint physical edges all four differences
lie in one open half-plane. The signed count is then a coboundary on
that cell. This avoids simplicity, planar topology and generic cuts.
-/
namespace Arena.Point.Planar

variable {X Y x y z s t : Site} {P Q : Site → Prop}

private def bit (z : Site) : Int := if z.1 < 0 then 0 else 1

private def countRay (z w : Site) : Int :=
  if z.1 < 0 then
    if w.1 < 0 then 0 else if 0 < z.2*w.1 - w.2*z.1 then 1 else 0
  else
    if w.1 < 0 then if 0 < w.2*z.1 - z.2*w.1 then -1 else 0 else 0

private theorem crossing_sign {a b : Int} {v w : Site}
    (hv : 0 < a*v.1 + b*v.2) (hw : 0 < a*w.1 + b*w.2)
    (l : v.1 < 0) (r : 0 ≤ w.1) :
    0 < v.2*w.1 - w.2*v.1 ↔ 0 < b := by
  have pos : 0 < b * (v.2*w.1 - w.2*v.1) := by
    have := Int.mul_nonneg (Int.le_of_lt hv) r
    have := Int.mul_neg_of_pos_of_neg hw l
    rw [show b * (v.2*w.1 - w.2*v.1) =
        (a*v.1 + b*v.2)*w.1 - (a*w.1 + b*w.2)*v.1 by grind]
    omega
  exact ⟨Int.pos_of_mul_pos_left pos,Int.pos_of_mul_pos_right pos⟩

private theorem open_side {a b : Int} {v w : Site}
    (hv : 0 < a*v.1 + b*v.2) (hw : 0 < a*w.1 + b*w.2) :
    countRay v w = if 0 < b then bit w - bit v else 0 := by
  by_cases l : v.1 < 0
  · by_cases r : w.1 < 0
    · simp [countRay,bit,l,r]
    · simp only [countRay,bit,l,r,↓reduceIte,crossing_sign hv hw l (by omega)]
      simp
  · by_cases r : w.1 < 0
    · simp only [countRay,bit,l,r,↓reduceIte,crossing_sign hw hv r (by omega)]
      simp
    · simp [countRay,bit,l,r]

private theorem above (v w : Site) (a : 0 < v.2) (b : 0 < w.2) :
    countRay v w = bit w - bit v := by
  simpa using open_side (v:=v) (w:=w) (a:=0) (b:=1) (by simpa) (by simpa)

private theorem below (v w : Site) (a : v.2 < 0) (b : w.2 < 0) :
    countRay v w = 0 := by
  simpa using open_side (v:=v) (w:=w) (a:=0) (b:=-1) (by simpa) (by simpa)

private theorem left (v w : Site) (a : v.1 < 0) (b : w.1 < 0) : countRay v w = 0 := by
  simp [countRay,a,b]

private theorem right (v w : Site) (a : 0 ≤ v.1) (b : 0 ≤ w.1) : countRay v w = 0 := by
  simp [countRay,Int.not_lt.mpr a,Int.not_lt.mpr b]

private def Sep (n x y s t : Site) : Prop :=
  projection n s < projection n x ∧ projection n s < projection n y ∧
  projection n t < projection n x ∧ projection n t < projection n y

private def between (a b k : Int) := min a b ≤ k ∧ k ≤ max a b

private theorem interval (a b c d : Int) :
    (c < a ∧ c < b ∧ d < a ∧ d < b) ∨ (a < c ∧ b < c ∧ a < d ∧ b < d) ∨
    ∃ k, between a b k ∧ between c d k := by
  by_cases low : max c d < min a b
  · left; omega
  by_cases high : max a b < min c d
  · right; left; omega
  exact .inr (.inr ⟨max (min a b) (min c d),by unfold between; omega,by unfold between; omega⟩)

private theorem unit_contains (e : Adj x y) (a : between x.1 y.1 z.1)
    (b : between x.2 y.2 z.2) : z = x ∨ z = y := by
  rcases e with rfl | rfl | rfl | rfl <;>
    simp only [between,Prod.ext_iff,E,W,N,S] at a b ⊢ <;> omega

private theorem separate (e : Adj x y) (f : Adj s t) (xs : x ≠ s) (ys : y ≠ s)
    (xt : x ≠ t) (yt : y ≠ t) : ∃ n, Sep n x y s t := by
  rcases interval x.1 y.1 s.1 t.1 with h|h|⟨a,u,v⟩
  · exact ⟨(1,0),by simpa [Sep,projection]⟩
  · exact ⟨(-1,0),by simpa [Sep,projection]⟩
  rcases interval x.2 y.2 s.2 t.2 with h|h|⟨b,w,k⟩
  · exact ⟨(0,1),by simpa [Sep,projection]⟩
  · exact ⟨(0,-1),by simpa [Sep,projection]⟩
  have ha := unit_contains (z:=(a,b)) e u w
  have hb := unit_contains (z:=(a,b)) f v k
  rcases ha with ha|ha <;> rcases hb with hb|hb <;> subst_vars <;> contradiction

private def diff (X Y x s : Site) : Site :=
  (projection X x-projection X s,projection Y x-projection Y s)

private theorem coordinate_side (det : determinant X Y ≠ 0) (n : Site)
    (h : projection n s < projection n x) :
    0 < (determinant X Y * determinant n Y) * (diff X Y x s).1 +
        (determinant X Y * determinant X n) * (diff X Y x s).2 := by
  have id : determinant n Y * (diff X Y x s).1 + determinant X n * (diff X Y x s).2 =
      determinant X Y * (projection n x-projection n s) := by
    simp only [determinant,diff,projection]
    grind
  have square : 0 < determinant X Y * determinant X Y := by
    by_cases gt : 0 < determinant X Y
    · exact Int.mul_pos gt gt
    · have h' : 0 < -determinant X Y := by omega
      simpa only [Int.neg_mul_neg] using Int.mul_pos h' h'
  rw [Int.mul_assoc,Int.mul_assoc,← Int.mul_add,id,← Int.mul_assoc]
  exact Int.mul_pos square (by omega)

private theorem cell (det : determinant X Y ≠ 0) (e : Adj x y) (f : Adj s t)
    (xs : x ≠ s) (ys : y ≠ s) (xt : x ≠ t) (yt : y ≠ t) :
    countRay (diff X Y x s) (diff X Y y s) + countRay (diff X Y y s) (diff X Y y t) =
    countRay (diff X Y x s) (diff X Y x t) + countRay (diff X Y x t) (diff X Y y t) := by
  obtain ⟨n,a,b,c,d⟩ := separate e f xs ys xt yt
  have u := coordinate_side det n a
  have v := coordinate_side det n b
  have w := coordinate_side det n c
  have z := coordinate_side det n d
  rw [open_side u v,open_side v z,open_side u w,open_side w z]
  split <;> omega

/-- At the near end, every vertex of the barrier is either strictly above
the observer or safely to its right. -/
def Near (X Y : Site) (P : Site → Prop) (s : Site) : Prop :=
  ∀ x, P x → projection X s + radius X ≤ projection X x ∨ projection Y s < projection Y x

def Far (X Y : Site) (P : Site → Prop) (t : Site) : Prop :=
  (∀ x, P x → projection X x < projection X t) ∨ (∀ x, P x → projection Y x < projection Y t)

private structure Trace (X Y : Site) (P : Site → Prop) (x y : Site)
    (H : Site → Int) : Prop where
  near : ∀ s, Near X Y P s → H s = bit (diff X Y y s) - bit (diff X Y x s)
  far : ∀ t, Far X Y P t → H t = 0
  deform : ∀ s t, Adj s t → ¬ P s → ¬ P t →
      H s + countRay (diff X Y y s) (diff X Y y t) =
      countRay (diff X Y x s) (diff X Y x t) + H t

private theorem trace_edge (det : determinant X Y ≠ 0) (e : Adj x y) (hx : P x) (hy : P y) :
    Trace X Y P x y (fun s => countRay (diff X Y x s) (diff X Y y s)) where
  near s h := by
    have d := projection_step X e
    have d' := projection_step X e.symm
    by_cases both : projection Y s < projection Y x ∧ projection Y s < projection Y y
    · exact above _ _ (by simp only [diff]; omega) (by simp only [diff]; omega)
    have := h x hx
    have := h y hy
    have a : 0 ≤ (diff X Y x s).1 := by simp only [diff]; omega
    have b : 0 ≤ (diff X Y y s).1 := by simp only [diff]; omega
    rw [right _ _ a b]
    simp [bit,Int.not_lt.mpr a,Int.not_lt.mpr b]
  far t h := by
    rcases h with h|h
    · exact left _ _ (by have := h _ hx; simp only [diff]; omega)
        (by have := h _ hy; simp only [diff]; omega)
    · exact below _ _ (by have := h _ hx; simp only [diff]; omega)
        (by have := h _ hy; simp only [diff]; omega)
  deform s t f hs ht := cell det e f
    (fun h => hs (h ▸ hx)) (fun h => hs (h ▸ hy))
    (fun h => ht (h ▸ hx)) (fun h => ht (h ▸ hy))

private theorem trace (det : determinant X Y ≠ 0) (a : Reach P x y) :
    ∃ H, Trace X Y P x y H := by
  induction a with
  | base h => exact ⟨fun _ => 0,⟨by simp,by simp,by simp⟩⟩
  | @step u v a e h ih =>
    obtain ⟨H,d⟩ := ih
    have g := trace_edge det e a.finish h
    let K (s : Site) := countRay (diff X Y u s) (diff X Y v s)
    change Trace X Y P u v K at g
    refine ⟨fun s => H s + K s,⟨?_,?_,?_⟩⟩
    · intro s hs
      rw [d.near s hs,g.near s hs]
      omega
    · intro s hs
      rw [d.far s hs,g.far s hs]; rfl
    · intro s t f hs ht
      have := d.deform s t f hs ht
      have := g.deform s t f hs ht
      omega

/-- A path from a near site to a far site must meet a barrier joining
the left to the bottom of its region, or the left to the right. -/
theorem barrier (det : determinant X Y ≠ 0) (a : Reach P x y) (b : Reach Q s t)
    (near : Near X Y P s) (far : Far X Y P t)
    (first : ∀ w, Q w → projection X x < projection X w)
    (last : (∀ w, Q w → projection Y y < projection Y w) ∨
      (∀ w, Q w → projection X w ≤ projection X y)) :
    ∃ w, P w ∧ Q w := by
  apply Classical.byContradiction
  intro disjoint
  obtain ⟨H,d⟩ := trace det a
  have equal := b.constant H (by
    intro u v hu hv e
    have defm := d.deform u v e (fun h => disjoint ⟨u,h,hu⟩) (fun h => disjoint ⟨v,h,hv⟩)
    have p : countRay (diff X Y x u) (diff X Y x v) = 0 :=
      left _ _ (by have := first u hu; simp only [diff]; omega)
        (by have := first v hv; simp only [diff]; omega)
    have q : countRay (diff X Y y u) (diff X Y y v) = 0 := by
      rcases last with h|h
      · exact below _ _ (by have := h u hu; simp only [diff]; omega)
          (by have := h v hv; simp only [diff]; omega)
      · exact right _ _ (by have := h u hu; simp only [diff]; omega)
          (by have := h v hv; simp only [diff]; omega)
    omega)
  have ex := first _ b.start
  have ey : projection X s ≤ projection X y := by
    rcases last with h|h
    · have := h _ b.start
      have := near _ a.finish
      omega
    · exact h _ b.start
  rw [d.near s near,d.far t far] at equal
  have lt : (diff X Y x s).1 < 0 := by simp only [diff]; omega
  have ge : ¬ (diff X Y y s).1 < 0 := by simp only [diff]; omega
  simp only [bit,ite_eq_left lt,ite_eq_right ge] at equal
  omega

/-- A concrete finite barrier can be chosen before the opposing path is
continued. Bounds here are existential and need not be searched for. -/
theorem finite_path (a : Reach P x y) (X Y : Site) :
    ∃ L : Int, Reach (fun z => P z ∧ projection X z ≤ L ∧ projection Y z ≤ L) x y := by
  induction a with
  | base h => exact ⟨max (projection X x) (projection Y x),.base ⟨h,by omega,by omega⟩⟩
  | @step u v _ e h ih =>
    obtain ⟨M,w⟩ := ih
    let L := max M (max (projection X v) (projection Y v))
    refine ⟨L,Reach.step (w.mono ?_) e ⟨h,by unfold L; omega,by unfold L; omega⟩⟩
    rintro z ⟨hz,c,k⟩
    exact ⟨hz,by unfold L; omega,by unfold L; omega⟩

end Arena.Point.Planar
