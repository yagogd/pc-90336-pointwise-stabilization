import Arena.TiltEdges

/-! Move an affine numerator in an equality-preserving direction until
the next constraint is tight. This proof includes attainment of the
blocking ratio, so no closure principle over the reals is needed. -/
namespace Arena.Slope

def slack (l : Template) (k : Int) (F : Signed) (a : Edge) : Int :=
  F a.2-F a.1 - k*l a.1 a.2

def freeCount (p q : Nat) (l : Template) (k : Int) (F : Signed) : Nat :=
  ((edges p q).filter fun a => decide (0 < slack l k F a)).length

def FixedOn (l : Template) (k : Int) (F H : Signed) :=
  ∀ x y, Tight l k F x y → H x = H y

def wall (M N : Int) (F H : Signed) : Signed := fun x => M*F x + N*H x

variable {p q : Nat} {s t x y v w : Site} {F H : Signed} {l : Template} {k d M N : Int}

theorem filter_short {α : Type} (P Q : α → Bool) (xs : List α)
    (imp : ∀ a ∈ xs, Q a = true → P a = true)
    (miss : ∃ a ∈ xs, P a = true ∧ Q a = false) :
    (xs.filter Q).length < (xs.filter P).length := by
  induction xs with
  | nil => simp at miss
  | cons a xs ih =>
    have h := imp a (by simp)
    have ht : ∀ x ∈ xs, Q x = true → P x = true := fun x m => imp x (by simp [m])
    by_cases hm : P a = true ∧ Q a = false
    · have hle : (xs.filter Q).length ≤ (xs.filter P).length := by
        clear ih imp miss h hm a
        induction xs with
        | nil => simp
        | cons a xs ih =>
          have hv := ht a (by simp)
          have hu := ih (fun x mx => ht x (by simp [mx]))
          cases p : P a <;> cases q : Q a <;> simp [p,q] at hv ⊢ <;> omega
      simp only [List.filter_cons,hm.1,hm.2,↓reduceIte,List.length_cons,Bool.false_eq_true]
      omega
    · obtain ⟨x,mx,hx⟩ := miss
      have m := (List.mem_cons.mp mx).resolve_left (fun e => hm (e ▸ hx))
      have lt := ih ht ⟨x,m,hx⟩
      cases p : P a <;> cases q : Q a <;> simp [p,q] at h ⊢ <;> omega

theorem Affine.wall (af : Affine p q v F) (ah : Affine p q w H) (M N : Int) :
    Affine p q (shift (times M v) (times N w)) (Slope.wall M N F H) :=
  (af.scale M).add (ah.scale N)

theorem slack_wall (l : Template) (k M N : Int) (F H : Signed) (a : Edge) :
    slack l (M*k) (wall M N F H) a = M*slack l k F a - N*(H a.1-H a.2) := by
  simp only [slack,wall,Int.mul_sub,Int.mul_assoc]
  omega

theorem step_to_wall (hp : 0 < p) (hq : 0 < q) (pl : TPeriodic p q l)
    (af : Affine p q v F) (lf : Fits l k F)
    (ah : Affine p q w H) (nw : w ≠ O) (fix : FixedOn l k F H) :
    ∃ M N : Int, 0 < M ∧ 0 < N ∧ Fits l (M*k) (wall M N F H) ∧
      freeCount p q l (M*k) (wall M N F H) < freeCount p q l k F := by
  let loss : Edge → Int := fun a => H a.1-H a.2
  let P := fun a => 0 < loss a
  obtain ⟨x,y,e,h⟩ := ah.decrease nw
  obtain ⟨a,ma,i,eq⟩ := edges_rep hp hq e
  have pos : P a := by
    have r := inc_move ah a.1 a.2 i
    simp only [pull,Prod.mk.injEq] at eq
    rw [eq.1,eq.2] at r
    dsimp only [P,loss]; omega
  obtain ⟨u,mu,hu,low⟩ := fraction_min P (slack l k F) loss (edges p q)
    (fun _ _ h => h) ⟨a,ma,pos⟩
  let M := loss u
  let N := slack l k F u
  have hM : 0 < M := hu
  have h0 (a : Edge) (ma : a ∈ edges p q) : 0 ≤ slack l k F a :=
    Int.sub_nonneg_of_le (lf _ _ (edges_adj ma))
  have vanish (a : Edge) (ma : a ∈ edges p q) (h : slack l k F a = 0) : loss a = 0 := by
    unfold slack at h
    have := fix a.1 a.2 ⟨edges_adj ma,by omega⟩
    dsimp only [loss]; omega
  have hN : 0 < N := by
    have v : 0 ≤ N := h0 u mu
    have nn : N ≠ 0 := fun h => Int.ne_of_gt hM (vanish u mu h)
    omega
  have wf : Fits l (M*k) (wall M N F H) := by
    apply fits_edges hp hq pl (af.wall ah M N)
    intro z mz
    have le : N*loss z ≤ M*slack l k F z := by
      by_cases good : P z
      · rw [Int.mul_comm M]; exact low z mz good
      · have d : loss z ≤ 0 := Int.le_of_not_gt good
        exact Int.le_trans (Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hN) d)
          (Int.mul_nonneg (Int.le_of_lt hM) (h0 z mz))
    have hsl : 0 ≤ slack l (M*k) (wall M N F H) z := by
      rw [slack_wall]; exact Int.sub_nonneg_of_le le
    unfold slack at hsl
    omega
  refine ⟨M,N,hM,hN,wf,?_⟩
  unfold freeCount
  apply filter_short
  · intro z mz
    simp only [decide_eq_true_eq,slack_wall]
    intro strict
    have le := h0 z mz
    by_cases eq : slack l k F z = 0
    · have d := vanish z mz eq
      dsimp only [loss] at d
      rw [d,eq,Int.mul_zero,Int.mul_zero] at strict; omega
    · omega
  · refine ⟨u,mu,decide_eq_true hN,?_⟩
    have hx : slack l (M*k) (wall M N F H) u = 0 := by
      rw [slack_wall]
      change M*N - N*M = 0
      rw [Int.mul_comm M,Int.sub_self]
    simp [hx]

end Arena.Slope
