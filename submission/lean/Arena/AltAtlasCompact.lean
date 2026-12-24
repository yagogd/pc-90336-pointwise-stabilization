import Arena.AltAtlasRepair

/-! Compact raises of unbounded height give a periodic certificate off
a finite patch. Take the lower envelope of translated dips that avoid
the pins. Far from them every lowering translate is available. -/
namespace Arena.Alt
open Arena.Point

variable {b u v w : Field} {p q M R D : Nat} {S : List Site} {x y z : Site}

def Dip (b : Field) (M R : Nat) (v : Field) : Prop :=
  Stabilizer b v ∧ (∃ z, v z = 0) ∧ ∀ x, R < radius x → v x = M

theorem dip_high (free : ¬∃ D, Controlled b D) (A : Nat) :
    ∃ M R v, A < M ∧ Dip b M R v := by
  have large : ∃ h, Compact h ∧ Raises b h ∧ ∃ x, A < h x := by
    apply Classical.byContradiction
    intro no
    exact free ⟨A,fun h hc hr x => Nat.le_of_not_gt (fun e => no ⟨h,hc,hr,x,e⟩)⟩
  obtain ⟨h,⟨R,cut⟩,high,a,ha⟩ := large
  obtain ⟨B,hB⟩ := bound_list h (fortSquare R)
  have bound (x : Site) : h x ≤ B := by
    by_cases small : radius x ≤ R
    · exact hB _ (radius_mem small)
    · rw [cut _ (by omega)]
      omega
  obtain ⟨z,_,hz⟩ := min_at (fun _ : Site => True) (fun x => B-h x) a trivial
  have top (x : Site) : h x ≤ h z := by
    have := hz x trivial
    have := bound z
    have := bound x
    omega
  refine ⟨h z,R,fun x => h z-h x,Nat.lt_of_lt_of_le ha (top _),?_,⟨z,Nat.sub_self _⟩,
    fun x hx => by simp [cut _ hx]⟩
  intro x
  have := high x
  have := top x
  have := top (E x)
  have := top (W x)
  have := top (N x)
  have := top (Arena.S x)
  simp only [incoming] at *
  omega

def Safe (v : Field) (M : Nat) (S : List Site) (d : Site) : Prop :=
  ∀ s ∈ S, v (shift s d) = M

def DipChoice (b v : Field) (M : Nat) (S : List Site) (x : Site) (k : Nat) : Prop :=
  k = M ∨ ∃ d, Period b d ∧ Safe v M S d ∧ k = v (shift x d)

structure DipMin (b v : Field) (M : Nat) (S : List Site) (w : Field) : Prop where
  choice : ∀ x, DipChoice b v M S x (w x)
  least : ∀ x k, DipChoice b v M S x k → w x ≤ k

theorem dip_minimum (b v : Field) (M : Nat) (S : List Site) :
    ∃ w, DipMin b v M S w := by
  obtain ⟨w,h⟩ := Classical.axiomOfChoice (fun x =>
    min_at (DipChoice b v M S x) id M (.inl rfl))
  exact ⟨w,fun x => (h x).1,fun x => (h x).2⟩

theorem DipMin.stab (h : DipMin b v M S w) (hb : Stable b) (hv : Stabilizer b v) :
    Stabilizer b w := by
  intro x
  rcases h.choice x with eq|⟨d,pd,safe,eq⟩
  · have cst : Stabilizer b (fun _ => M) := by
      intro z
      have := hb z
      simp only [incoming]
      omega
    exact stab_local cst eq (fun y _ => h.least y M (.inl rfl))
  · exact stab_local (stab_translate hv pd) eq (fun y _ => h.least y _ (.inr ⟨_,pd,safe,rfl⟩))

theorem DipMin.pin (h : DipMin b v M S w) (hx : x ∈ S) : w x = M := by
  rcases h.choice x with eq|⟨_,_,safe,eq⟩
  · exact eq
  · exact eq.trans (safe x hx)

def FreeMin (b v w : Field) (x : Site) : Prop :=
  ∀ d, Period b d → w x ≤ v (shift x d)

theorem DipMin.far (h : DipMin b v M S w) (dip : Dip b M R v) (small : ∀ s ∈ S, radius s ≤ D)
    (hx : D + 2*R < radius x) : FreeMin b v w x := by
  intro d pd
  by_cases outside : R < radius (shift x d)
  · rw [dip.2.2 _ outside]
    exact h.least _ _ (.inl rfl)
  · refine h.least _ _ (.inr ⟨d,pd,?_,rfl⟩)
    intro s hs
    have := small s hs
    apply dip.2.2
    simp only [radius,shift] at *
    omega

theorem FreeMin.bound (h : FreeMin b v w x) (dip : Dip b M R v)
    (hp : 0 < p) (hq : 0 < q) (per : Axial b p q) : w x ≤ toll (p+q) 0 := by
  obtain ⟨z,hz⟩ := dip.2.1
  obtain ⟨r,d,small,pd,eq⟩ := per.representative hp hq (offset z x)
  have zero : v (shift r (shift x d)) = 0 := by
    rw [shift_comm x d,← shift_assoc,← eq]
    simpa [offset,shift] using hz
  have stab : Stabilizer (fun _ => 0) v := by
    intro y
    have := dip.1 y
    change 0 + incoming v y ≤ _
    omega
  have moved := stab_translate stab (z := shift x d) (fun _ => rfl)
  have low := to_origin moved r (p+q) 0 small (Nat.le_of_eq zero)
  rw [O_shift] at low
  exact Nat.le_trans (h d pd) low

theorem FreeMin.compare (h : FreeMin b v w x) (l : DipMin b v M S w)
    (pd : Period b z) (eq : y = shift x z) : w x ≤ w y := by
  rcases l.choice y with high|⟨d,hd,_,e⟩
  · rw [high]
    exact l.least x _ (.inl rfl)
  · rw [e,eq,shift_assoc]
    exact h _ (pd.plus hd)

end Arena.Alt
