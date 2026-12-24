import Arena.PointGrow
import Arena.TiltMax

/-! Finite certificates of membership in signed binary closures. The
seed set may be infinite. Restrictions apply to updates only, so even
seeds outside the update region contribute on the first step. -/

namespace Arena.Finite

open Point Slope

def growCount (c : Signed) (seed zone : Region) : Nat → Field
  | 0 => fun x => bif seed x then 1 else 0
  | t+1 => fun x =>
    if growCount c seed zone t x = 1 ∨
      zone x = true ∧ 4 ≤ c x + (incoming (growCount c seed zone t) x : Int)
    then 1 else 0

def growTest (c : Signed) (seed zone : Region) (z : Site) (t : Nat) : Bool :=
  decide (growCount c seed zone t z = 1)

def growAll (c : Signed) (seed zone : Region) (zs : List Site) (t : Nat) : Bool :=
  zs.all fun z => growTest c seed zone z t

variable {c : Signed} {seed zone : Region} {x y : Site} {t m : Nat}

theorem growCount_le (c : Signed) (seed zone : Region) (t : Nat) (x : Site) :
    growCount c seed zone t x ≤ 1 := by
  cases t with
  | zero => simp only [growCount]; cases seed x <;> decide
  | succ t => simp only [growCount]; split <;> decide

theorem growCount_later (h : growCount c seed zone t x = 1) (le : t ≤ m) :
    growCount c seed zone m x = 1 := by
  induction le with
  | refl => exact h
  | step _ ih => exact ite_eq_left (Or.inl ih)

theorem growCount_sound (c : Signed) (seed zone : Region) (z : Site) (t : Nat)
    (h : growCount c seed zone t z = 1) :
    Grow c (fun x => seed x = true) (fun x => zone x = true) z := by
  intro P avoid quota hz
  have cmp (i : Nat) (x : Site) : growCount c seed zone i x ≤ off P x := by
    induction i generalizing x with
    | zero =>
      by_cases hx : P x
      · simp only [growCount,Bool.eq_false_iff.mpr (avoid x hx),Bool.cond_false]
        exact Nat.zero_le _
      · rw [off_false hx]; exact growCount_le ..
    | succ i ih =>
      by_cases hx : P x
      · have init := ih x
        rw [off_true hx] at init ⊢
        have miss (u : zone x = true) :
            c x + (incoming (growCount c seed zone i) x : Int) ≤ 3 := by
          have := quota x hx u
          have := incoming_mono ih x
          unfold SQuota at *
          omega
        simp only [growCount]
        rw [ite_eq_right]
        · exact Nat.le_refl _
        · rintro (eq|⟨u,big⟩)
          · omega
          · have := miss u; omega
      · rw [off_false hx]; exact growCount_le ..
  have := cmp t z
  rw [h,off_true hz] at this
  omega

theorem growCount_complete (c : Signed) (seed zone : Region) (z : Site)
    (h : Grow c (fun x => seed x = true) (fun x => zone x = true) z) :
    ∃ t, growCount c seed zone t z = 1 := by
  let P := fun x => ¬ ∃ t, growCount c seed zone t x = 1
  have avoid (x : Site) (hx : P x) (sx : seed x = true) : False :=
    hx ⟨0,by simp only [growCount,sx,Bool.cond_true]⟩
  have ex (y : Site) : ∃ n, ∀ m ≥ n, off P y ≤ growCount c seed zone m y := by
    by_cases hy : P y
    · exact ⟨0,fun _ _ => by rw [off_true hy]; exact Nat.zero_le _⟩
    obtain ⟨n,hn⟩ := Classical.byContradiction hy
    exact ⟨n,fun m le => by rw [off_false hy,growCount_later hn le]; exact Nat.le_refl _⟩
  have quota (x : Site) (hx : P x) (u : zone x = true) : SQuota c P x := by
    obtain ⟨t,ready⟩ := finite_sync (fun y i => off P y ≤ growCount c seed zone i y) ex
      [E x,W x,N x,S x]
    have cmp := ready t (Nat.le_refl _)
    have le : incoming (off P) x ≤ incoming (growCount c seed zone t) x :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
        (cmp (E x) (by simp)) (cmp (W x) (by simp))) (cmp (N x) (by simp))) (cmp (S x) (by simp))
    unfold SQuota
    apply Int.le_of_not_gt
    intro big
    exact hx ⟨t+1,by simp only [growCount]; exact ite_eq_left (Or.inr ⟨u,by omega⟩)⟩
  exact Classical.byContradiction (h P avoid quota)

theorem growTest_iff (c : Signed) (seed zone : Region) (z : Site) :
    Grow c (fun x => seed x = true) (fun x => zone x = true) z ↔
      ∃ t, growTest c seed zone z t = true := by
  simp only [growTest,decide_eq_true_eq]
  exact ⟨growCount_complete c seed zone z,fun ⟨t,h⟩ => growCount_sound c seed zone z t h⟩

theorem growAll_iff (c : Signed) (seed zone : Region) (zs : List Site) :
    (∀ z ∈ zs, Grow c (fun x => seed x = true) (fun x => zone x = true) z) ↔
      ∃ t, growAll c seed zone zs t = true := by
  simp only [growAll,List.all_eq_true,growTest,decide_eq_true_eq]
  constructor
  · intro h
    have ex (z : Site) : ∃ n, ∀ m ≥ n, z ∈ zs → growCount c seed zone m z = 1 := by
      by_cases hz : z ∈ zs
      · obtain ⟨n,hn⟩ := growCount_complete c seed zone z (h z hz)
        exact ⟨n,fun _ le _ => growCount_later hn le⟩
      · exact ⟨0,fun _ _ h' => (hz h').elim⟩
    obtain ⟨n,hn⟩ := finite_sync (fun z i => z ∈ zs → growCount c seed zone i z = 1) ex zs
    exact ⟨n,fun z hz => hn n (Nat.le_refl _) z hz hz⟩
  · rintro ⟨t,h⟩ z hz
    exact growCount_sound c seed zone z t (h z hz)

end Arena.Finite
