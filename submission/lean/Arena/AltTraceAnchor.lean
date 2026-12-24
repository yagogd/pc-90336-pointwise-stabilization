import Arena.AltTraceCap

/-! Raise the realizing field uniformly along a backward half-strip.
The forward translates have a common bound on the pins. Taking a
pointwise maximum over them gives an admissible bounded support. -/
namespace Arena.Alt.Trace
open Arena.Point Arena.Slope

variable {b a : Field} {xs : List (Site × Nat)} {H g h : Signed}
    {X Y : Site} {B : Nat} {K : Int}

def Rear (H : Signed) (X Y : Site) : Prop :=
  ∀ (B : Nat) (K : Int), ∃ T : Int, ∀ x, (projection Y x).natAbs ≤ B →
    projection X x ≤ -T → K ≤ H x

structure Ray (b : Field) (H : Signed) (X Y : Site) : Prop where
  per : Period b X
  det : determinant X Y ≠ 0
  orth : projection Y X = 0
  front : ∀ x, ∃ M : Int, ∀ j : Nat, H (shift x (times j X)) ≤ M
  rear : Rear H X Y

theorem Ray.pos (r : Ray b H X Y) : 0 < projection X X := self_pos (det_nz r.det)

theorem Ray.sync (r : Ray b H X Y) (l : List Site) :
    ∃ B : Int, ∀ x ∈ l, ∀ j : Nat, H (shift x (times j X)) ≤ B := by
  induction l with
  | nil => exact ⟨0,fun _ e => by contradiction⟩
  | cons i l ih =>
    obtain ⟨M,hi⟩ := r.front i
    obtain ⟨N,hn⟩ := ih
    refine ⟨max M N,?_⟩
    intro x hx j
    rcases List.mem_cons.mp hx with e|e
    · subst x; have := hi j; omega
    · have := hn _ e j; omega

theorem sweep (ph : Physical b h) (per : Period b X) :
    ∃ g, Physical b g ∧ (∀ x, h x ≤ g x) ∧ (∀ x, g (shift x X) ≤ g x) ∧
      ∀ x, ∃ i : Nat, g x = h (shift x (times i X)) := by
  obtain ⟨M,hM⟩ := ph.2
  obtain ⟨j,hj⟩ := Classical.axiomOfChoice (fun x : Site =>
    intMax (fun _ : Nat => True) (fun n => h (shift x (times n X))) 0 trivial
      M (fun _ _ => hM _))
  let g (x : Site) := h (shift x (times (j x) X))
  have ge (x : Site) (i : Nat) : h (shift x (times i X)) ≤ g x := (hj x).2 i trivial
  have good : Good b g := by
    intro x
    exact ((ph.1.move (period_multiple per (j x))) x).lift rfl (fun y _ => ge y _)
  refine ⟨g,⟨good,M,fun _ => hM _⟩,fun x => by simpa [shift_O] using ge x 0,?_,
    fun x => ⟨j x,rfl⟩⟩
  intro x
  have e := ge x (j (shift x X)+1)
  rw [Int.natCast_succ,times_add,times_one,shift_comm _ X,← shift_assoc] at e
  exact e

theorem backward_induction (pos : 0 < projection X X) (orth : projection Y X = 0)
    (step : ∀ x, h (shift x X) ≤ h x) (T : Int)
    (block : ∀ x, (projection Y x).natAbs ≤ B → -T-projection X X ≤ projection X x →
      projection X x ≤ -T → K ≤ h x) :
    ∀ x, (projection Y x).natAbs ≤ B → projection X x ≤ -T → K ≤ h x := by
  suffices ∀ n : Nat, ∀ x, (projection Y x).natAbs ≤ B → projection X x ≤ -T →
      -T-projection X x ≤ n → K ≤ h x from
    fun x small low => this (-T-projection X x).toNat _ small low (by omega)
  intro n
  induction n with
  | zero => intro x a b c; exact block x a (by omega) b
  | succ n ih =>
    intro x a b c
    by_cases close : -T-projection X X ≤ projection X x
    · exact block x a close b
    apply Int.le_trans _ (step x)
    exact ih _ (by rw [projection_shift,orth,Int.add_zero]; exact a)
      (by rw [projection_shift]; omega) (by rw [projection_shift]; omega)

theorem Ray.anchor (r : Ray b H X Y) (env : Finite.PinnedEnvelope b (Finite.sources xs) a H)
    (B : Nat) (K : Int) :
    ∃ g T, Physical b g ∧ Finite.Capped (Finite.sources xs) a g ∧
      ∀ x, (projection Y x).natAbs ≤ B → projection X x ≤ -(T:Int) → K ≤ g x := by
  obtain ⟨C,pc⟩ := r.sync (Finite.sources xs)
  obtain ⟨T,ht⟩ := r.rear B (K+C)
  let R := (radius X+radius Y)*(T.natAbs+(projection X X).natAbs+B)
  obtain ⟨h,hh,eq⟩ := env.localize (R+Finite.sourceRadius xs)
  have hc : Finite.Capped (Finite.sources xs) a h := by
    intro x hx; rw [eq _ (by have := Finite.sources_bound hx; omega)]; exact env.ceiling _ hx
  have maj := env.major h hh hc
  obtain ⟨g,ph,ge,step,hit⟩ := sweep hh r.per
  refine ⟨_,T,ph.plus (-C),?_,backward_induction r.pos r.orth
    (fun x => Int.add_le_add_right (step x) _) T ?_⟩
  · intro x hx
    dsimp only
    obtain ⟨i,e⟩ := hit x
    have := pc x hx i
    have := maj (shift x (times i X))
    omega
  · intro x a b c
    have rad : radius x ≤ R := NearBox.radius_bound r.det (by unfold NearBox; omega)
    have h := ge x
    rw [eq x (by omega)] at h
    have := ht x a c
    omega

end Arena.Alt.Trace
