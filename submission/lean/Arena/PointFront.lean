import Arena.PointEnvelope
import Arena.PointComponents

/-!
Completion of partial half-plane forts in two dimensions. If the omitted
region does not wind, fill all its sufficiently high components. If both
regions wind, their components have bounded width transverse to a single
line, and one obtains opposite full fronts. No simple-cycle decomposition
or Jordan curve theorem is used.
-/
namespace Arena.Point

variable {P U : Site → Prop} {b : Field} {F : Region} {p q : Nat} {n x : Site}

/-- The local quota holds by comparison with a fort, which may depend on
the centre. This is also meaningful for the empty region. -/
def Supported (b : Field) (P : Site → Prop) : Prop :=
  ∀ x, P x → ∃ F, Fort b F ∧ F x = true ∧ ∀ y, Adj x y → F y = true → P y

theorem Supported.fort (h : Supported b P) (ne : ∃ x, P x) :
    ∃ G, Fort b G ∧ ∀ x, G x = true ↔ P x := by
  classical
  let G : Region := fun x => decide (P x)
  have iffG (x : Site) : G x = true ↔ P x := by simp [G]
  obtain ⟨x,hx⟩ := ne
  refine ⟨G,⟨⟨x,(iffG _).mpr hx⟩,?_⟩,iffG⟩
  intro z hz
  obtain ⟨F,fort,inside,include'⟩ := h _ ((iffG z).mp hz)
  have le (y : Site) (a : Adj z y) : outside G y ≤ outside F y := by
    by_cases fy : F y = true
    · simp [outside,(iffG _).mpr (include' y a fy),fy]
    · simp only [outside,ite_eq_right fy]; split <;> omega
  apply Nat.le_trans _ (fort.2 z inside)
  apply Nat.add_le_add_left
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (le (E z) (.inl rfl)) (le (W z) (.inr (.inl rfl))))
    (le (N z) (.inr (.inr (.inl rfl))))) (le (S z) (.inr (.inr (.inr rfl))))

theorem Supported.component (h : Supported b P) (x : Site) : Supported b (Reach P x) := by
  intro y a
  obtain ⟨F,f,hy,w⟩ := h y a.finish
  exact ⟨F,f,hy,fun z e hz => a.step e (w z e hz)⟩

theorem Supported.winds (h : Supported b P) (ne : ∃ x, P x) (hb : Recurrent b)
    (hp : 0 < p) (hq : 0 < q) : Winds P p q := by
  obtain ⟨x,hx⟩ := ne
  obtain ⟨G,fg,m⟩ := (h.component x).fort ⟨x,.base hx⟩
  apply winds_of_unbounded (x:=x) hp hq
  intro r
  obtain ⟨y,e,far⟩ := hb _ fg r
  exact ⟨y,(m y).mp e,far⟩

theorem high_projection (ne : n ≠ O) (u : Int) : ∃ x, u ≤ projection n x := by
  have zero : Axial (fun _ => 0) 1 1 := fun _ _ _ => rfl
  obtain ⟨d,_,negd⟩ := negativePeriod zero (by decide) (by decide) ne
  have many (k : Nat) : ∃ x, (k : Int) ≤ projection n x := by
    induction k with
    | zero => exact ⟨O,by simp [projection,O]⟩
    | succ k ih =>
      obtain ⟨x,h⟩ := ih
      exact ⟨shift x (neg d), by rw [projection_shift,projection_neg']; omega⟩
  obtain ⟨x,h⟩ := many u.toNat
  exact ⟨x,by omega⟩
where
  projection_neg' (n d : Site) : projection n (neg d) = -projection n d := by
    simp only [projection,neg,Int.mul_neg]
    omega

theorem complete_front (h : Supported b P) (ne : n ≠ O) (lo hi : Int)
    (floor : ∀ x, P x → lo ≤ projection n x)
    (full : ∀ x, hi ≤ projection n x → P x) : FullFront b n := by
  obtain ⟨x,hx⟩ := high_projection ne hi
  obtain ⟨G,fort,e⟩ := h.fort ⟨x,full _ hx⟩
  exact ⟨G,lo,hi,fort,fun y hy => floor _ ((e y).mp hy),fun y hy => (e y).mpr (full _ hy)⟩

def Upper (P : Site → Prop) (n : Site) (t : Int) (x : Site) : Prop :=
  P x ∧ ∀ y, Reach P x y → t ≤ projection n y

theorem Upper.move {x y : Site} {t : Int} (a : Upper P n t x) (e : Adj x y) (m : P y) :
    Upper P n t y := by
  refine ⟨m,fun z path => a.2 z (((Reach.base a.1).step e m).trans path)⟩

theorem Upper.high {t : Int} (a : Upper P n t x) : t ≤ projection n x :=
  a.2 x (.base a.1)

theorem Supported.upper (h : Supported b P) (n : Site) (t : Int) :
    Supported b (Upper P n t) := by
  intro x hx
  obtain ⟨F,fort,hx',included⟩ := h x hx.1
  exact ⟨F,fort,hx',fun y e hy => hx.move e (included y e hy)⟩

theorem whole (hb : Stable b) : Fort b (fun _ => true) := by
  refine ⟨⟨O,rfl⟩,?_⟩
  intro x _
  simpa [incoming,outside] using hb x

/-- Fill whole components of the omitted set that lie safely above the cut.
This formulation does not require the components to be finite. -/
theorem fill (hb : Stable b) (ne : n ≠ O) (narrow : Narrow (fun x => ¬ P x) n)
    (h : Supported b U) (lo hi : Int)
    (floor : ∀ x, U x → lo ≤ projection n x)
    (full : ∀ x, P x → hi ≤ projection n x → U x) : FullFront b n := by
  let W := Upper (fun x => ¬ P x) n (hi + radius n)
  let V (x : Site) := U x ∨ W x
  have support : Supported b V := by
    intro x hx
    rcases hx with hu | hw
    · obtain ⟨F,fort,hf,inside⟩ := h x hu
      exact ⟨F,fort,hf,fun y e hy => .inl (inside y e hy)⟩
    · refine ⟨_,whole hb,rfl,?_⟩
      intro y e _
      by_cases good : P y
      · have d := projection_step n e.symm
        have := hw.high
        exact .inl (full y good (by omega))
      · exact .inr (hw.move e good)
  obtain ⟨D,a⟩ := narrow
  apply complete_front support ne (min lo (hi+radius n)) (hi+radius n+D)
  · intro x hx
    rcases hx with left|right
    · have := floor x left; omega
    · have := right.high; omega
  · intro x high
    by_cases hx : P x
    · exact .inl (full x hx (by omega))
    · refine .inr ⟨hx,?_⟩
      intro y r
      have := a _ _ r.symm
      omega

theorem thin_front (hb : Stable b) (h : Supported b P)
    (ne : n ≠ O) (left : Narrow P n) (right : Narrow (fun x => ¬ P x) n) :
    FullFront b n := by
  obtain ⟨D,w⟩ := left
  apply fill hb ne right (h.upper n 0) 0 D (fun _ hx => hx.high)
  intro x hx high
  refine ⟨hx,?_⟩
  intro y a
  have := w _ _ a.symm
  omega

/-- The periodic union of all translates and the upward union of translates. -/
def Sweep (F : Region) (p q : Nat) (x : Site) : Prop :=
  ∃ i, F (moveBy p q i x) = true

def SweepUp (F : Region) (p q : Nat) (n x : Site) : Prop :=
  ∃ i, F (moveBy p q i x) = true ∧ projection n (disp p q i) ≤ 0

theorem sweep_per (F : Region) (p q : Nat) : Periodic (Sweep F p q) p q := by
  intro x i
  constructor
  · rintro ⟨j,h⟩
    rw [move_add] at h
    exact ⟨_,h⟩
  · rintro ⟨j,h⟩
    exact ⟨shift (neg i) j,by rw [← move_add,move_back]; exact h⟩

theorem sweep_supported (per : Axial b p q) (fort : Fort b F) :
    Supported b (Sweep F p q) := by
  rintro x ⟨i,hx⟩
  exact ⟨_,fort.translated (per.period i.1 i.2),hx,fun y _ hy => ⟨i,hy⟩⟩

theorem sweepUp_supported (per : Axial b p q) (fort : Fort b F) (n : Site) :
    Supported b (SweepUp F p q n) := by
  rintro x ⟨i,hx,small⟩
  exact ⟨_,fort.translated (per.period i.1 i.2),hx,fun y _ hy => ⟨i,hy,small⟩⟩

theorem sweepUp_full (F : Region) (hp : 0 < p) (hq : 0 < q) (n : Site) :
    ∃ B, ∀ x, Sweep F p q x → B ≤ projection n x → SweepUp F p q n x := by
  have ex (r : Site) : ∃ B : Int, ∀ x, repOf p q x = r → Sweep F p q x →
      B ≤ projection n x → SweepUp F p q n x := by
    by_cases exists' : Sweep F p q r
    · obtain ⟨j,h⟩ := exists'
      refine ⟨projection n (moveBy p q j r),?_⟩
      intro x hx _ high
      have a : moveBy p q (x.1/(p:Int),x.2/(q:Int)) r = x := by
        rw [← hx]
        simp only [moveBy,repOf,residue_expand _ hp,residue_expand _ hq]
      let i : Site := shift (neg (x.1/(p:Int),x.2/(q:Int))) j
      have e : moveBy p q i x = moveBy p q j r := by
        have back := move_back p q (x.1/(p:Int),x.2/(q:Int)) r
        rw [a] at back
        unfold i
        rw [← move_add,back]
      have k := projection_move n p q i x
      rw [e] at k
      exact ⟨i,by rw [e]; exact h,by omega⟩
    · refine ⟨0,?_⟩
      intro x hx hit _
      have : Sweep F p q (repOf p q x) := ((sweep_per F p q).reduce hp hq x).mpr hit
      exact False.elim (exists' (hx ▸ this))
  obtain ⟨g,hg⟩ := Classical.axiomOfChoice ex
  obtain ⟨m,u⟩ := bound_list (fun r => (g r).toNat) (residuesBox p q)
  refine ⟨(m : Int),?_⟩
  intro x hx high
  have := u _ (repOf_mem hp hq x)
  exact hg (repOf p q x) x rfl hx (by omega)

/-- Either completion in the same direction or a pair of opposed fronts.
The second branch records the transverse bounds for both sets of classes. -/
theorem front_alternative (hb : Stable b) (rec' : Recurrent b)
    (per : Axial b p q) (hp : 0 < p) (hq : 0 < q)
    (fort : Fort b F) (ne : n ≠ O) (lo : Int)
    (floor : ∀ x, F x = true → lo ≤ projection n x) :
    FullFront b n ∨ ∃ m, m ≠ O ∧ FullFront b m ∧ FullFront b (neg m) ∧
      Narrow (Sweep F p q) m ∧ Narrow (fun x => ¬ Sweep F p q x) m := by
  let P := Sweep F p q
  have wind : Winds P p q := by
    obtain ⟨a,ha⟩ := fort.1
    exact (sweep_supported per fort).winds ⟨a,O,by simp [moveBy,O,ha]⟩ rec' hp hq
  by_cases other : Winds (fun x => ¬ P x) p q
  · obtain ⟨m,hm,l,r⟩ := both_narrow hp hq (sweep_per F p q) (fun _ e d => d e) wind other
    have supp := sweep_supported per fort
    exact .inr ⟨m,hm,thin_front hb supp hm l r,
      thin_front hb supp (neg_ne hm) l.negate r.negate,l,r⟩
  · obtain ⟨B,hB⟩ := sweepUp_full F hp hq n
    left
    apply fill hb ne (narrow_no_wind hp hq other n) (sweepUp_supported per fort n) lo B _ hB
    rintro x ⟨i,hi,low⟩
    have := floor _ hi
    rw [projection_move] at this
    omega

theorem recurrent_front (hb : Stable b) (rec' : Recurrent b)
    (per : Axial b p q) (hp : 0 < p) (hq : 0 < q)
    (ne : n ≠ O) (h : HalfFort b n) : ∃ m, m ≠ O ∧ FullFront b m := by
  obtain ⟨F,lo,fort,floor⟩ := h
  rcases front_alternative hb rec' per hp hq fort ne lo floor with a|⟨m,hm,c,_⟩
  · exact ⟨n,ne,a⟩
  · exact ⟨m,hm,c⟩

end Arena.Point
