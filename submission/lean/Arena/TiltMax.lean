import Arena.TiltCore

/-! Capacity as a maximal locally realizable function and the local surgery principle. -/
namespace Arena.Slope

variable {b : Field} {f g h w : Signed} {x y z : Site} {p q D : Nat}

/-- A maximum of integers only needs a one-sided bound. -/
theorem intMax {α : Type} (P : α → Prop) (F : α → Int) (a : α) (ha : P a)
    (K : Int) (bd : ∀ i, P i → F i ≤ K) :
    ∃ i, P i ∧ ∀ j, P j → F j ≤ F i := by
  obtain ⟨i,hi,least⟩ := min_at P (fun i => (K-F i).toNat) a ha
  exact ⟨i,hi,fun j hj => by
    have := bd i hi; have := bd j hj; have := least j hj; omega⟩

theorem finite_sync {α : Type} (P : α → Nat → Prop)
    (ex : ∀ i, ∃ n, ∀ m ≥ n, P i m) (l : List α) :
    ∃ n, ∀ m ≥ n, ∀ i ∈ l, P i m := by
  induction l with
  | nil => exact ⟨0,fun _ _ _ e => by simp at e⟩
  | cons i l ih =>
    obtain ⟨n,hn⟩ := ex i
    obtain ⟨m,hm⟩ := ih
    refine ⟨max n m,fun k hk j hj => ?_⟩
    rcases List.mem_cons.mp hj with rfl|e
    · exact hn k (by omega)
    · exact hm k (by omega) j e

theorem finite_sync_ball (P : Site → Nat → Prop)
    (ex : ∀ i, ∃ n, ∀ m ≥ n, P i m) (r : Nat) :
    ∃ n, ∀ m ≥ n, ∀ i, radius i ≤ r → P i m := by
  obtain ⟨n,hn⟩ := finite_sync P ex (fortSquare r)
  exact ⟨n,fun m hm i hi => hn m hm i ((mem_fortSquare ..).mpr (by unfold radius at hi; omega))⟩

theorem local_maximum {d : Signed}
    (h : ∀ x, ∃ f, Local b f ∧ f x = d x ∧ ∀ y, f y ≤ d y) : Local b d := by
  have join (l : List Site) :
      ∃ g, Local b g ∧ (∀ y, g y ≤ d y) ∧ ∀ x ∈ l, g x = d x := by
    induction l with
    | nil =>
      obtain ⟨g,hg,_,le⟩ := h O
      exact ⟨g,hg,le,fun _ h => by simp at h⟩
    | cons x l ih =>
      obtain ⟨u,hu,eu,ule⟩ := h x
      obtain ⟨v,hv,vle,ev⟩ := ih
      refine ⟨_,hu.join hv,fun y => by have := ule y; have := vle y; omega,?_⟩
      intro y hy
      have := ule y
      have := vle y
      rcases List.mem_cons.mp hy with rfl|h'
      · omega
      · have := ev y h'; omega
  intro r
  obtain ⟨g,hg,_,e⟩ := join (fortSquare r)
  obtain ⟨w,hw,eq⟩ := hg r
  exact ⟨w,hw,fun x hx => (eq x hx).trans (e x ((mem_fortSquare ..).mpr
    (by unfold radius at hx; omega)))⟩

theorem local_closure {d : Signed}
    (h : ∀ r : Nat, ∃ f, Local b f ∧ ∀ x, radius x ≤ r → f x = d x) : Local b d := by
  intro r
  obtain ⟨f,hf,e⟩ := h r
  obtain ⟨g,hg,eg⟩ := hf r
  exact ⟨g,hg,fun x hx => (eg x hx).trans (e x hx)⟩

theorem Local.le_of_upper (hf : Local b f)
    (h : ∀ g, Held b g → g x ≤ w x) : f x - f O ≤ w x := by
  obtain ⟨g,hg,eg⟩ := hf (radius x)
  have := h _ hg.hold
  simpa only [eg _ (Nat.le_refl _),eg O (by simp [O,radius])] using this

/-- Splice a larger local solution on any subset. Only oriented edges leaving
the subset impose an extra condition. -/
theorem Good.splice {U : Site → Prop} [DecidablePred U] (hf : Good b f) (hg : Good b g)
    (edge : ∀ x y, U x → Adj x y → ¬ U y → g y ≤ f y) :
    Good b (fun x => if U x then max (f x) (g x) else f x) := by
  have high (x : Site) : f x ≤ if U x then max (f x) (g x) else f x := by split <;> omega
  intro x
  by_cases hx : U x
  · refine (hf.join hg x).lift (by simp [hx]) ?_
    intro y e
    by_cases hy : U y
    · simp [hy]
    · have h := edge x y hx e hy
      simp only [hy,↓reduceIte]; omega
  · exact (hf x).lift (by simp [hx]) (fun y _ => high y)

theorem Local.modify (hf : Local b f) (hg : Good b g)
    (equal : ∃ K : Nat, ∀ x, K < radius x → f x = g x) : Local b g := by
  obtain ⟨K,e⟩ := equal
  intro r
  let R := K + r + 1
  obtain ⟨v,hv,eq⟩ := hf (R+1)
  let a : Signed := fun x => if radius x ≤ R then g x else v x
  have small (x : Site) (hx : radius x ≤ R + 1) : a x = g x := by
    dsimp [a]; split
    · rfl
    · exact (eq x hx).trans (e x (by unfold R at *; omega))
  have large (x : Site) (hx : R ≤ radius x) : a x = v x := by
    dsimp [a]; split
    · exact (e x (by unfold R at *; omega)).symm.trans (eq x (by omega)).symm
    · rfl
  refine ⟨a,⟨?_,?_⟩,fun x hx => small x (by unfold R; omega)⟩
  · intro x
    by_cases hy : radius x ≤ R
    · exact (hg x).lift (small x (by omega)) (fun y he => Int.le_of_eq
        (small y (by have := radius_adj he; omega)).symm)
    · exact (hv.1 x).lift (large x (by omega)) (fun y he => Int.le_of_eq
        (large y (by have := radius_adj he.symm; omega)).symm)
  · obtain ⟨A,hA⟩ := hv.2
    obtain ⟨B,hB⟩ := finite_signed_bound g R
    refine ⟨max A (B:Int),fun x => ?_⟩
    by_cases hx : radius x ≤ R
    · have := hB x (by unfold radius at hx; unfold Box; omega)
      rw [small x (by omega)]; omega
    · rw [large x (by omega)]; exact Int.le_trans (hA x) (Int.le_max_left ..)

theorem Local.splice {U : Site → Prop} [DecidablePred U] (hf : Local b f) (hg : Good b g)
    (fin : ∃ R : Nat, ∀ x, U x → radius x ≤ R)
    (edge : ∀ x y, U x → Adj x y → ¬ U y → g y ≤ f y) :
    Local b (fun x => if U x then max (f x) (g x) else f x) := by
  obtain ⟨R,r⟩ := fin
  refine hf.modify (hf.good.splice hg edge) ⟨R,fun x hx => ?_⟩
  have : ¬ U x := fun e => Nat.not_lt_of_le (r x e) hx
  simp [this]

/-- Every solution below a locally realizable one with a diverging margin
at infinity is itself locally realizable. -/
theorem Local.engulf (hf : Local b f) (hg : Good b g)
    (grow : ∀ K : Int, ∃ R : Nat, ∀ x, R < radius x → g x + K ≤ f x) : Local b g := by
  refine local_closure (fun r => ?_)
  obtain ⟨k,hk⟩ := finite_signed_bound (fun x => f x - g x) r
  obtain ⟨R,hR⟩ := grow k
  refine ⟨_,(hf.plus (-k)).modify ((hf.good.plus (-k)).join hg) ⟨R,fun x hx => ?_⟩,?_⟩
  · have := hR x hx
    omega
  · intro x hx
    have := hk x (by unfold radius at hx; unfold Box; omega)
    omega

/-- Normalized upper envelope. Only constructed after a uniform gradient bound. -/
structure Cap (b : Field) (d : Signed) : Prop where
  top : ∀ g, Held b g → ∀ x, g x ≤ d x
  attains : ∀ x, ∃ g, Held b g ∧ g x = d x

theorem cap_exists (hb : Stable b) (hd : GradientBound b D) : ∃ d, Cap b d := by
  have bd (x : Site) (f : Signed) (hf : Held b f) :
      f x ≤ ((D*radius x : Nat) : Int) := by
    have := (hf.1.local.slope hd).origin x; rw [hf.2] at this; omega
  have m (x : Site) := intMax (Held b) (fun f => f x) _ (Held.zero hb) _ (bd x)
  obtain ⟨F,hF⟩ := Classical.axiomOfChoice m
  exact ⟨fun x => F x x,fun f hf x => (hF x).2 f hf,fun x => ⟨F x,(hF x).1,rfl⟩⟩

variable {d : Signed}

theorem Cap.zero (hd : Cap b d) : d O = 0 := by
  obtain ⟨g,hg,h⟩ := hd.attains O
  exact h.symm.trans hg.2

theorem Cap.nonnegative (hd : Cap b d) (hb : Stable b) (x : Site) : 0 ≤ d x :=
  hd.top _ (Held.zero hb) x

theorem Cap.local (hd : Cap b d) : Local b d := by
  apply local_maximum
  intro x
  obtain ⟨f,hf,eq⟩ := hd.attains x
  exact ⟨f,hf.1.local,eq,hd.top f hf⟩

theorem Cap.dom (hd : Cap b d) (hf : Local b f) (x : Site) : f x - f O ≤ d x :=
  hf.le_of_upper (fun _ hg => hd.top _ hg _)

theorem Cap.subadd (hd : Cap b d) (hz : Period b z) (x : Site) :
    d (shift x z) ≤ d x + d z := by
  have h := hd.dom (hd.local.move hz) x
  simp only [O_shift] at h; omega

theorem Cap.unique {d' : Signed} (hd : Cap b d) (h' : Cap b d') : d = d' := by
  funext x
  have h := hd.dom h'.local x
  have k := h'.dom hd.local x
  rw [h'.zero] at h; rw [hd.zero] at k; omega

theorem Cap.comparison (hd : Cap b d) {U : Site → Prop} (hg : Good b g)
    (atOrigin : g O ≤ 0) (fin : ∃ R : Nat, ∀ x, U x → radius x ≤ R)
    (edge : ∀ x y, U x → Adj x y → ¬ U y → g y ≤ d y) (hx : U x) :
    g x ≤ d x := by
  classical
  have l := hd.local.splice hg fin edge
  have h := hd.dom l x
  simp only [hx,↓reduceIte,hd.zero] at h
  split at h <;> omega

theorem explosive_iff_cap (hp : 0 < p) (hq : 0 < q)
    (per : Axial b p q) (hb : Stable b) : Explosive b ↔ ∃ d, Cap b d := by
  constructor
  · intro he
    obtain ⟨D,hD⟩ := (explosive_iff_gradient hp hq per hb).mp he
    exact cap_exists hb hD
  · rintro ⟨d,hd⟩
    apply (explosive_iff_drop hb).mpr
    obtain ⟨G,hG⟩ := finite_signed_bound d 1
    refine ⟨G,fun v hv y ey => ?_⟩
    have := hG y (by rcases ey with rfl|rfl|rfl|rfl <;> decide)
    have h := hd.dom (of_stabilizer hv 0).local y
    omega

end Arena.Slope
