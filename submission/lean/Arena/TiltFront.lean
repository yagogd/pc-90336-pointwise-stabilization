import Arena.TiltSurround
import Arena.PointOrigin

/-! A full front admits a potential on the original rectangular lattice:
take the first occupied translate in every residue. A row is relaxed by
one on omitted edges only. -/
namespace Arena.Slope

open Arena.Point

variable {b c : Field} {p q D r : Nat} {s t x y v w a z i e n : Site}
  {F G H d f g : Signed} {l : Template} {k A B : Int}

theorem full_ne (hp : 0 < p) (hq : 0 < q) (ne : n ≠ O) : fullSlope p q n ≠ O := by
  intro eq
  have x := congrArg Prod.fst eq
  have y := congrArg Prod.snd eq
  simp only [O,fullSlope] at x y
  exact ne (Prod.ext ((Int.mul_eq_zero.mp x).resolve_right (by omega))
    ((Int.mul_eq_zero.mp y).resolve_right (by omega)))

theorem front_labels (phase : PhaseData b c p q f)
    (front : FullFront c n) (ne : n ≠ O) :
    ∃ F, Affine p q (fullSlope p q n) F ∧
      ∀ x, SQuota (res b f) (fun y => F x ≤ F y) x := by
  obtain ⟨S,lo,hi,fort,lower,upper⟩ := front
  let v := fullSlope p q n
  let P := fun x j => S (moveBy p q j x) = true
  have move (x j : Site) : projection n (moveBy p q j x) = dot n x + dot v j :=
    (affine_dot p q n) x j
  have ex (x : Site) : ∃ j, P x j ∧ ∀ i, P x i → -dot v i ≤ -dot v j := by
    obtain ⟨z,hz⟩ := unbounded_dot (full_ne phase.hp phase.hq ne) (hi-dot n x)
    change hi-dot n x < dot v z at hz
    refine intMax (P x) (fun j => -dot v j) z (upper _ (by rw [move]; omega)) (dot n x-lo) ?_
    intro j hj
    have hh := lower _ hj
    rw [move] at hh
    omega
  let j := fun x => Classical.choose (ex x)
  let F := fun x => -dot v (j x)
  have pick (x : Site) : P x (j x) := (Classical.choose_spec (ex x)).1
  have mx (x i : Site) (h : P x i) : -dot v i ≤ F x := (Classical.choose_spec (ex x)).2 i h
  refine ⟨F,?_,?_⟩
  · intro x i
    have h := mx x (shift i (j (moveBy p q i x))) (by unfold P; rw [move_sum]; exact pick _)
    have g := mx (moveBy p q i x) (vec i (j x))
      (by unfold P; rw [← move_sum,plus_vec]; exact pick _)
    rw [dot_shift] at h; rw [dot_vec] at g
    change F (moveBy p q i x) = F x + dot v i
    unfold F at *; omega
  · intro x
    have h := fort.2 _ (pick x)
    have hc : c (moveBy p q (j x) x) = c x := phase.per x (j x).1 (j x).2
    obtain ⟨e,w,a,g⟩ := move_succ p q (j x) x
    let T := fun y => F x ≤ F y
    have le (y : Site) : off T y ≤ outside S (moveBy p q (j x) y) := by
      by_cases good : S (moveBy p q (j x) y) = true
      · have b1 : T y := mx y (j x) good
        rw [off_true b1]; exact Nat.zero_le _
      · simp only [outside,good]; exact off_le_one _ _
    have := le (E x); have := le (W x); have := le (N x); have := le (Arena.S x)
    change (res b f x) + (incoming (off T) x : Int) ≤ 3
    rw [phase.residual]
    unfold incoming at h ⊢
    rw [hc,e,w,a,g] at h
    omega

noncomputable def lowerRow (f : Signed) (P : Site → Site → Prop) : Template :=
  fun x y => f y - f x - (off (P x) y : Int)

def Invariant (p q : Nat) (P : Site → Site → Prop) :=
  ∀ x y i, P (moveBy p q i x) (moveBy p q i y) ↔ P x y

theorem lower_valid (P : Site → Site → Prop) (h : ∀ x, SQuota (res b f) (P x) x) :
    Valid b (lowerRow f P) := by
  intro x; have := h x
  simp only [SQuota,res,incoming,ValidAt,lowerRow] at this ⊢
  omega

theorem lower_periodic {P : Site → Site → Prop} (af : Affine p q v f) (h : Invariant p q P) :
    TPeriodic p q (lowerRow f P) := by
  intro x y i _
  unfold lowerRow
  rw [inc_move af]
  by_cases a : P x y
  · rw [off_true ((h x y i).mpr a),off_true a]
  · rw [off_false (mt (h x y i).mp a),off_false a]

theorem lower_fits (f : Signed) (P : Site → Site → Prop) : Fits (lowerRow f P) 1 f := by
  intro x y _
  unfold lowerRow; omega

theorem lower_tight {P : Site → Site → Prop} (e : Tight (lowerRow f P) 1 f x y) :
    P x y := by
  have h := e.2
  apply Classical.byContradiction; intro bad
  rw [lowerRow,off_false bad] at h; omega

theorem monotone_invariant (af : Affine p q v F) :
    Invariant p q (fun x y => F x ≤ F y) := by
  intro x y i; dsimp only; rw [af,af]; omega

theorem quota_mate (hp : 0 < p) (hq : 0 < q)
    (af : Affine p q v f) (ag : Affine p q a G)
    (quota : ∀ x, SQuota (res b f) (fun y => G x ≤ G y) x)
    (pos : 0 < dot a i) :
    ∃ w, Mate b p q f w ∧ dot v i < dot w i := by
  let P := fun x y => G x ≤ G y
  have pl := lower_periodic af (monotone_invariant ag)
  have vl := lower_valid P quota
  have lf := lower_fits f P
  obtain ⟨M,hm,hM⟩ := lf.tangent hp hq af ag (fun _ _ h => lower_tight h)
  have mem := hM M (Int.le_refl M)
  rw [Int.mul_one] at mem
  have lt : M*dot v i < dot (shift (times M v) a) i := by
    rw [dot_symm (shift _ _) i,dot_shift,dot_times,dot_symm i v,dot_symm i a]
    omega
  obtain ⟨w,mw,e⟩ := mem.integer_outside hp hq pl hm lt
  exact ⟨w,⟨_,pl,vl,lf,mw⟩,e⟩

theorem NormalAt.polar (h : NormalAt b p q f v i) (af : Affine p q v f)
    (phase : PhaseData b c p q f) : Polar c (lattice p q i) := by
  intro n pos front
  have ne : n ≠ O := fun e => by simp [e,projection,O] at pos
  obtain ⟨F,aF,quota⟩ := front_labels phase front ne
  change 0 < dot n (lattice p q i) at pos
  rw [physical_as_index] at pos
  obtain ⟨w,mw,gt⟩ := quota_mate phase.hp phase.hq af aF quota pos
  exact Int.not_le_of_gt gt (h w (.inr mw))

end Arena.Slope
