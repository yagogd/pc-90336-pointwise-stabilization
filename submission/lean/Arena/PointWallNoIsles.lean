import Arena.PointWallClasses

/-! No isolated finite components in either limiting strict comparison.
For a deficit the reason is local maximality of the pinned envelope.
For an excess a highest level within the component is a fort. -/
namespace Arena.Pinned

open Arena.Slope Arena.Point Arena.Alt.Trace

variable {b c a : Field} {xs : List (Site × Nat)} {H g h f : Signed}
  {p q D J R B : Nat} {X Y z v d x y : Site} {i j A k m : Int}
  {P Q : Site → Prop}

theorem Tail.escapes (tail : Tail P Q X Y d)
    (A : Int) (no : ∀ x, P x → (∀ y, Reach P x y → A ≤ projection Y y) → Escapes P x)
    (hx : Q x) : Escapes Q x := by
  intro K
  apply Classical.byContradiction
  intro small
  have tight (z) (r : Reach Q x z) : radius z ≤ K := Nat.le_of_not_gt (fun e => small ⟨z,r,e⟩)
  let F (z : Site) (n : Nat) :=
    (P (shift z (times n d)) ↔ Q z) ∧ A ≤ projection Y (shift z (times n d))
  obtain ⟨N,ok⟩ := finite_sync F (tail.to_infinity A) (fortSquare (K+1))
  let t := times N d
  have fit (z) (hz : radius z ≤ K+1) : F z N := ok _ (Nat.le_refl _) z (radius_mem hz)
  have project (z) (r : Reach P (shift x t) z) :
      ∃ w, z = shift w t ∧ Reach Q x w := by
    induction r with
    | base _ => exact ⟨x,rfl,.base hx⟩
    | @step u v r e hv ih =>
      obtain ⟨w,rfl,hw⟩ := ih
      let s := shift v (neg t)
      have eq : v = shift s t := by apply Prod.ext <;> simp only [s,neg,shift] <;> omega
      have adj : Adj w s := by
        have h := adj_shift e (neg t)
        rw [show shift (shift w t) (neg t) = w by
          apply Prod.ext <;> simp only [shift,neg] <;> omega] at h
        exact h
      rw [eq] at hv
      have sm := Nat.le_trans (radius_adj adj) (Nat.add_le_add_right (tight w hw) _)
      exact ⟨s,eq,hw.step adj ((fit s sm).1.mp hv)⟩
  have start : P (shift x t) := (fit x (by have := tight x (.base hx); omega)).1.mpr hx
  have high (z) (r : Reach P (shift x t) z) : A ≤ projection Y z := by
    obtain ⟨w,rfl,hw⟩ := project z r
    exact (fit w (by have := tight w hw; omega)).2
  obtain ⟨z,pz,far⟩ := no _ start high (K+radius t)
  obtain ⟨w,rfl,rw⟩ := project z pz
  have := radius_add w t
  have := tight w rw
  omega

theorem deficit_unbounded (env : Finite.PinnedEnvelope b (Finite.sources xs) a H)
    (gg : Good b g) (x : Site) (hx : H x < g x)
    (high : ∀ y, Reach (fun w => H w < g w) x y →
      (radius Y * Finite.sourceRadius xs : Nat) + (1:Int) ≤ projection Y y) :
    Escapes (fun w => H w < g w) x := by
  intro n
  apply Classical.byContradiction
  intro no
  apply isolated env gg hx ⟨n,fun y r => Nat.le_of_not_gt (fun e => no ⟨y,r,e⟩)⟩
  intro y r pin
  exact Nat.not_le_of_lt (far_site Y _ y (by have := high y r; omega)) (Finite.sources_bound pin)

theorem excess_unbounded (phase : PhaseData b c p q f)
    (rec' : Recurrent c) (good : Good b H) (hx : f x + m < H x) :
    Escapes (fun w => f w + m < H w) x := by
  intro n
  apply Classical.byContradiction; intro no
  let C := Reach (fun w => f w + m < H w) x
  have tight (w) (hw : C w) : radius w ≤ n := Nat.le_of_not_gt (fun e => no ⟨w,hw,e⟩)
  obtain ⟨B,hB⟩ := finite_signed_bound (fun w => H w-f w) n
  obtain ⟨z,hz,top⟩ := intMax C (fun w => H w-f w) x (.base hx) B (by
    intro w hw
    have := hB w (by have := tight w hw; unfold Box; unfold radius at this; omega)
    omega)
  let P (w) := C w ∧ H w - f w = H z - f z
  have sup : Supported c P := by
    apply quota_supported
    intro w hw
    apply contact_quota phase good hw.2
    intro y e
    by_cases active : f y + m < H y
    · have r : C y := hw.1.step e active
      exact ⟨top _ r,fun eq => ⟨r,eq⟩⟩
    · have gt := hz.finish
      exact ⟨by omega,fun he => False.elim (by omega)⟩
  obtain ⟨F,fort,eq⟩ := sup.fort ⟨z,hz,rfl⟩
  obtain ⟨y,fy,far⟩ := rec' _ fort n
  exact Nat.not_le_of_lt far (tight _ ((eq _).mp fy).1)

theorem Tail.nonzero (tail : Tail P Q X Y d) : d ≠ O := by
  intro e
  have := tail.pos
  simp [e,projection,O] at this

theorem Tail.axis (tail : Tail P Q X Y d) : determinant X d ≠ 0 :=
  det_swap (orthogonal_det tail.nonzero (det_nz tail.det) tail.tangent)

end Arena.Pinned
