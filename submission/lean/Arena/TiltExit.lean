import Arena.TiltStrict

/-! A realized rounding of a point in the relative interior of an exposed
face cannot share a valid template with a strictly outgoing slope.
Adjoining one integral outgoing slope suffices to surround the rounding. -/
namespace Arena.Slope

variable {b : Field} {p q D r : Nat} {s t x y v w a z i e : Site}
  {F H d f g : Signed} {l : Template} {k c A B : Int}

theorem Exposed.plus_one (h : Exposed b p q v k t) (u : Setting b p q D d)
    (out : dot v t < k*dot w t) (C : Nat) :
    ∃ B : Nat, ∀ i, B < radius i →
      (∃ z, Linked b p q z ∧ dot v i+C < k*dot z i) ∨ dot v i+C < k*dot w i := by
  let R := radius v + k.natAbs*(budgetRadius p q + radius w)
  let P := fun a => ∃ z, (Linked b p q z ∨ z = w) ∧ a = vec v (times k z)
  have bd (a : Site) (ma : P a) : radius a ≤ R := by
    obtain ⟨z,mz,rfl⟩ := ma
    have low : radius z ≤ budgetRadius p q + radius w := by
      rcases mz with h|rfl
      · have := h.radius_bound u; omega
      · omega
    apply Nat.le_trans (vec_rad _ _)
    rw [radius_times]; exact Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_left _ low)
  have strict (i : Site) (ni : i ≠ O) : ∃ a, P a ∧ 0 < dot a i := by
    rcases h.strict (a:=vec v (times k w)) (by rw [gap_point]; omega) i ni with a|⟨z,mz,hz⟩
    · exact ⟨_,⟨_,.inr rfl,rfl⟩,a⟩
    · exact ⟨_,⟨_,.inl mz,rfl⟩,by rw [gap_point]; omega⟩
  refine ⟨gapSize R C,fun i hi => ?_⟩
  apply Classical.byContradiction; intro bad
  apply Nat.not_le_of_gt hi
  apply gap_bound bd strict
  rintro a ⟨z,mz,rfl⟩
  rw [gap_point]
  rcases mz with m|rfl
  · have ng : ¬ dot v i+C < k*dot z i := fun e => bad (.inl ⟨z,m,e⟩)
    omega
  · have ng : ¬ dot v i+C < k*dot z i := fun e => bad (.inr e)
    omega

theorem Exposed.cap_far (h : Exposed b p q v k t) (u : Setting b p q D d)
    (out : dot v t < k*dot w t)
    (nf : Near f k (fun x => dot v (cell p q x))) (ag : Affine p q w g)
    (A B : Int) :
    ∃ r : Nat, ∀ x, r < radius x → f x+A ≤ max (d x+B) (g x) := by
  obtain ⟨T,hT⟩ := nf.upper A
  obtain ⟨L,hL⟩ := (ag.near u.hp u.hq).rescale k
  let J := (D*(p+q):Nat)
  let C := (T+k*(J-B)).natAbs+(T+L).natAbs
  obtain ⟨r,hr⟩ := h.plus_one u out C
  refine ⟨p+q+(p+q)*r,fun x hx => ?_⟩
  have ht := hT x
  rcases hr _ (cell_growth u.hp u.hq x r hx) with ⟨z,lz,gt⟩|gt
  · have e := lz.under u (cell p q x)
    rw [Int.one_mul] at e
    have small : dot z (cell p q x) ≤ d x + J := Int.le_trans e (u.drift x)
    have m := Int.mul_le_mul_of_nonneg_left small (Int.le_of_lt h.pos)
    rw [Int.mul_add] at m
    apply Int.le_trans _ (Int.le_max_left ..)
    apply Int.le_of_mul_le_mul_left _ h.pos
    rw [Int.mul_add k (d x) B]
    have extra : T+k*J-k*B ≤ C := by
      have hh : T+k*(J-B) ≤ C := by dsimp only [C]; omega
      rw [Int.mul_sub] at hh
      omega
    omega
  · have e := hL x
    dsimp only at e
    rw [Int.mul_one] at e
    apply Int.le_trans _ (Int.le_max_right ..)
    apply Int.le_of_mul_le_mul_left _ h.pos
    have extra : T+L ≤ C := by dsimp [C]; omega
    omega

theorem Exposed.out_local (h : Exposed b p q v k t) (u : Setting b p q D d)
    (out : dot v t < k*dot w t) (nf : Near f k (fun x => dot v (cell p q x)))
    (ag : Affine p q w g) (lf : Fits l 1 f) (lg : Fits l 1 g) (vl : Valid b l)
    (loc : Local b f) : Local b g := by
  apply local_closure
  intro r
  obtain ⟨A,hA⟩ := signed_above f g r
  obtain ⟨B,hB⟩ := signed_below d g r
  let H := fun x => max (d x+B) (min (f x+A) (g x))
  have gh : Good b H := (u.cap.local.good.plus B).join (((lf.plus A).min lg).good vl)
  refine ⟨H,((u.cap.local.plus B).join (loc.plus A)).modify gh ?_,?_⟩
  · obtain ⟨R,hR⟩ := h.cap_far u out nf ag A B
    refine ⟨R,fun x hx => ?_⟩
    have := hR x hx
    change max (d x+B) (f x+A) = H x
    dsimp only [H]; omega
  · intro x hx
    have := hA x hx; have := hB x hx
    dsimp only [H]; omega

theorem Exposed.no_exit (h : Exposed b p q v k t) (u : Setting b p q D d)
    (nf : Near f k (fun x => dot v (cell p q x))) (loc : Local b f)
    (pl : TPeriodic p q l) (vl : Valid b l) (lf : Fits l 1 f) (mem : Member p q l v k)
    (hc : 0 < c) (mw : Member p q l w c) (out : c*dot v t < k*dot w t) : False := by
  obtain ⟨z,mz,ge⟩ := mw.integer_ge u.hp u.hq pl hc t
  have high := Int.mul_le_mul_of_nonneg_left ge (Int.le_of_lt h.pos)
  have gt : dot v t < k*dot z t := by
    apply Int.lt_of_mul_lt_mul_left _ (Int.le_of_lt hc)
    rw [show c*(k*dot z t) = k*(c*dot z t) by grind]; omega
  have link : Linked b p q z := by
    apply h.anchor.push h.pos pl vl mem mz
    obtain ⟨g,ag,lg⟩ := mz
    exact ⟨g,ag,h.out_local u gt nf ag lf lg vl loc⟩
  exact Int.not_le_of_gt gt (h.sits z link)

end Arena.Slope
