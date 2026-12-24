import Arena.WorkEscape
import Arena.WorkWords
import Arena.FinitePins

/-!
The highest infinite level of a bounded odometer has a finite set of
exceptions to the binary update. It need not be possible to observe that
level globally. Instead one certifies a finite seed by ordinary first
firings and checks unbounded binary growth.
-/

namespace Arena.Work
open Slope Point

variable {b u : Field} {xs : List (Site × Nat)} {k : Nat} {A : Site → Prop}

theorem first_level (hu : Stabilizer (deposit b xs) u)
    (seed : ∀ x, A x → 0 < u x) (x : Site) (hx : Fire (fun y => b y) A x) :
    0 < u x := by
  let P (y : Site) := u y = 0
  have avoid (y) (hy : P y) (a : A y) : False := Nat.ne_of_gt (seed y a) hy
  have le (y) : off P y ≤ u y := by
    by_cases h : P y
    · rw [off_true h]; omega
    · rw [off_false h]; unfold P at h; omega
  have quota (y) (hy : P y) (_ : True) : SQuota (fun z => b z) P y := by
    have := hu y
    have := deposit_le b xs y
    have := incoming_mono le y
    unfold P at hy
    change (b y : Int) + (incoming (off P) y : Int) ≤ 3
    omega
  exact Nat.pos_of_ne_zero (hx P avoid quota)

/-- Outside the source collar and the neighbours of higher sites, a
(k+1)-st firing needs a quota of earlier (k+1)-st firings. -/
theorem level (hu : Odometer (deposit b xs) u)
    (small : Exterior.Bounded (fun x => k+1 < u x)) :
    ∃ D : Site → Prop, Exterior.Bounded D ∧ (∀ x, D x → k < u x) ∧
      ∀ x, k < u x → Fire (fun y => b y) D x := by
  obtain ⟨R,hr⟩ := small
  let r := max (R+1) (Finite.sourceRadius xs)
  let D (x : Site) := k < u x ∧ radius x ≤ r
  let F := Fire (fun y => (b y : Int)) D
  let P (x : Site) := ¬ F x
  have stage (t : Nat) (x) (hx : k < count (deposit b xs) t x) : F x := by
    induction t generalizing x with
    | zero => simp [count] at hx
    | succ t ih =>
      by_cases done : k < count (deposit b xs) t x
      · exact ih x done
      have step' : enabled (deposit b xs) (count (deposit b xs) t) x ∧
          count (deposit b xs) t x = k := by
        rw [count,step] at hx
        split at hx
        · exact ⟨by assumption,by omega⟩
        · omega
      by_cases near : radius x ≤ r
      · exact Grow.seed ⟨Nat.lt_of_lt_of_le hx (least_action hu.1 _ _),near⟩
      have away : x ∉ Finite.sources xs := fun h =>
        near (Nat.le_trans (Finite.sources_bound h) (Nat.le_max_right ..))
      apply Classical.byContradiction
      intro px
      have cap (y) (e : Adj x y) :
          count (deposit b xs) t y ≤ k + off P y := by
        by_cases hit : k < count (deposit b xs) t y
        · have g : ¬ P y := fun neg => neg (ih y hit)
          rw [off_false g]
          refine Nat.le_trans (least_action hu.1 _ _) (Nat.le_of_not_gt (fun more => ?_))
          exact near (Nat.le_trans (radius_adj e.symm)
            (Nat.le_trans (Nat.succ_le_succ (hr y more)) (Nat.le_max_left ..)))
        · omega
      have pay : (b x : Int) + (incoming (off P) x : Int) ≤ 3 :=
        Grow.out (c := fun y => b y) (A := D) (U := fun _ => True) px trivial
      have ineq := step'.1
      unfold enabled at ineq
      rw [step'.2,Finite.away away] at ineq
      have := cap (E x) (.inl rfl)
      have := cap (W x) (.inr (.inl rfl))
      have := cap (N x) (.inr (.inr (.inl rfl)))
      have := cap (S x) (.inr (.inr (.inr rfl)))
      unfold incoming at ineq pay
      omega
  refine ⟨D,⟨r,fun x h => h.2⟩,fun x h => h.1,fun x hx => ?_⟩
  obtain ⟨t,ht⟩ := hu.2 x
  exact stage t x (ht.symm ▸ hx)

theorem highest (hb : Stable b) (hu : Odometer (deposit b xs) u) (big : ¬ Small u) :
    ∃ k : Nat, (¬ Exterior.Bounded (fun x => k < u x)) ∧
      Exterior.Bounded (fun x => k+1 < u x) := by
  obtain ⟨K,bound⟩ := bounded_of_list hb xs (no_explosion_iff.mpr ⟨_,hu.1⟩)
  let L (n : Nat) := ¬ Exterior.Bounded (fun x => n < u x)
  have bd (n) (hn : L n) : (n : Int) ≤ K := by
    apply Int.le_of_not_gt
    intro gt
    apply hn
    refine ⟨0,fun x hx => ?_⟩
    obtain ⟨t,ht⟩ := hu.2 x
    have := bound x t
    change n < u x at hx
    omega
  obtain ⟨k,hk,top⟩ := intMax L (fun n => n) 0 big K bd
  refine ⟨k,hk,Classical.byContradiction (fun h => ?_)⟩
  have := top (k+1) h
  omega

/-- Only the common time for the finite seed, its sites and the pump
data will have to be searched for. The level is absent from the test. -/
theorem infinite_iff_pump {p q : Nat} (per : Axial b p q) (hb : Stable b)
    (hp : 0 < p) (hq : 0 < q) (pc : ¬ InfiniteAt (deposit b xs) O) :
    (¬ FiniteWork (deposit b xs)) ↔ ∃ (l : List Site) (t : Nat) (Y : Site),
      (∀ x ∈ l, 0 < count (deposit b xs) t x) ∧
      Shoots (fun y => b y) (fun x => x ∈ l) Y := by
  obtain ⟨u,hu⟩ := odometer_of_not_explodes (b := deposit b xs) (fun h => pc (h O))
  rw [finite_iff_small hu]
  constructor
  · intro big
    obtain ⟨k,large,small⟩ := highest hb hu big
    obtain ⟨D,fin,lower,above⟩ := level hu small
    obtain ⟨l,hl⟩ := fin.list
    have eq : D = (fun x => x ∈ l) := funext (fun x => propext (hl x).symm)
    subst D
    obtain ⟨Y,pump⟩ := (escape per hb hp hq fin).mp (by
      rintro ⟨R,hr⟩
      exact large ⟨R,fun x hx => hr x (above x hx)⟩)
    have reach (x) : ∃ t, ∀ s ≥ t, u x ≤ count (deposit b xs) s x := by
      obtain ⟨t,ht⟩ := hu.2 x
      exact ⟨t,fun _ e => Nat.le_trans (Nat.le_of_eq ht.symm) (count_mono _ e _)⟩
    obtain ⟨t,ht⟩ := finite_sync _ reach l
    exact ⟨l,t,Y,fun x hx => Nat.lt_of_le_of_lt (Nat.zero_le k)
      (Nat.lt_of_lt_of_le (lower x hx) (ht t (Nat.le_refl _) x hx)),pump⟩
  · rintro ⟨l,t,Y,seed,pump⟩ ⟨R,hr⟩
    apply (escape per hb hp hq (bounded_list l)).mpr ⟨Y,pump⟩
    exact ⟨R,fun x hx => hr x (first_level hu.1
      (fun y hy => Nat.lt_of_lt_of_le (seed y hy) (least_action hu.1 t y)) x hx)⟩

end Arena.Work
