import Arena.PointSector
import Arena.TiltBand

/-!
Signed quotas for intermediate phases, including phases with negative
residuals. A total offer is expressed as two lexicographic perturbations
with a shared primary field. On the input table the partial version
agrees exactly with ReverseOffer.
-/
namespace Arena.Point

open Arena.Slope

variable {b c : Field} {a f h : Signed} {p q : Nat} {n x y z u X Y v : Site}
variable {I J : Site → Prop} {dual : Bool}

def SQuota (a : Signed) (P : Site → Prop) (x : Site) : Prop :=
  a x + (incoming (off P) x : Int) ≤ 3

def SSide (a : Signed) (p q : Nat) (X Y : Site) (I : Site → Prop)
    (H : Signed) : Prop :=
  ∃ L : Signed, ∀ x, I (repOf p q x) → SQuota a (Allowed p q X Y I H L x) x

def Offered (a : Signed) (p q : Nat) (X Y : Site) (dual : Bool) (I : Site → Prop) : Prop :=
  ∃ H, SSide a p q X Y I H ∧ (dual = true → SSide a p q (neg X) Y I H)

def SOffer (a : Signed) (p q : Nat) (X Y : Site) (dual : Bool) : Prop :=
  ∃ I, (∃ x, I (repOf p q x)) ∧ Offered a p q X Y dual I

def TotalOffer (a : Signed) (p q : Nat) (X Y : Site) (dual : Bool) : Prop :=
  Offered a p q X Y dual (fun _ => True)

theorem signed_iff (eq : ∀ x, a x = (c x : Int)) :
    SOffer a p q X Y dual ↔ ReverseOffer c p q X Y dual := by
  have side (n : Site) (J : Site → Prop) (H : Signed) :
      SSide a p q n Y J H ↔ SideOffer c p q n Y J H := by
    simp only [SSide,SideOffer,SQuota,Quota,eq]
    exact exists_congr fun _ => forall_congr' fun _ => imp_congr_right fun _ => by omega
  simp only [SOffer,Offered,ReverseOffer,side]
  constructor
  · rintro ⟨J,ne,H,ok⟩
    exact ⟨J,H,ne,ok⟩
  · rintro ⟨J,H,ne,ok⟩
    exact ⟨J,ne,H,ok⟩

theorem off_le_one (P : Site → Prop) (y : Site) : off P y ≤ 1 := by
  unfold off
  split <;> omega

theorem off_true {P : Site → Prop} (h : P x) : off P x = 0 := by simp [off,h]

theorem off_false {P : Site → Prop} (h : ¬ P x) : off P x = 1 := by simp [off,h]

theorem SQuota.mono {P Q : Site → Prop} (h : SQuota a P x)
    (incl : ∀ y, Adj x y → P y → Q y) : SQuota a Q x := by
  have cmp (y : Site) (e : Adj x y) : off Q y ≤ off P y := by
    by_cases h : P y
    · rw [off_true (incl y e h)]; exact Nat.zero_le _
    · rw [off_false h]; exact off_le_one _ _
  have := cmp (E x) (.inl rfl)
  have := cmp (W x) (.inr (.inl rfl))
  have := cmp (N x) (.inr (.inr (.inl rfl)))
  have := cmp (S x) (.inr (.inr (.inr rfl)))
  unfold SQuota incoming at h ⊢
  omega

def Indexed (p q : Nat) (I : Site → Prop) (x : Site) : Prop := I (repOf p q x)

theorem indexed_per (p q : Nat) (I : Site → Prop) : Periodic (Indexed p q I) p q :=
  fun x i => by simp only [Indexed,rep_move]

theorem Offered.quota (h : Offered a p q X Y dual I) (hx : Indexed p q I x) :
    SQuota a (Indexed p q I) x := by
  obtain ⟨_,⟨_,first⟩,_⟩ := h
  exact (first _ hx).mono (fun _ _ g => g.1)

theorem Offered.supported (h : Offered a p q X Y dual I) (eq : ∀ x, a x = (c x : Int)) :
    Supported c (Indexed p q I) := by
  apply quota_supported
  intro x hx
  have w := h.quota hx
  unfold SQuota at w
  rw [eq] at w
  unfold Quota
  omega

open scoped Classical in
noncomputable def flag (P : Site → Prop) (x : Site) : Int := if P x then 1 else 0

theorem flag_add (P : Site → Prop) (x : Site) : flag P x + (off P x : Int) = 1 := by
  by_cases e : P x <;> simp [flag,off,e]

theorem flag_zero {P : Site → Prop} (h : ¬ P x) : flag P x = 0 := by simp [flag,h]
theorem flag_one {P : Site → Prop} (h : P x) : flag P x = 1 := by simp [flag,h]
theorem flag_range (P : Site → Prop) (x : Site) : 0 ≤ flag P x ∧ flag P x ≤ 1 := by
  by_cases e : P x <;> simp [flag,e]

noncomputable def raise (f : Signed) (P : Site → Prop) : Signed := fun x => f x + flag P x

theorem affine_raise (aff : Affine p q v f) (I : Site → Prop) :
    Affine p q v (raise f (Indexed p q I)) := by
  intro x i
  have flag_eq : flag (Indexed p q I) (moveBy p q i x) = flag (Indexed p q I) x := by
    by_cases h : Indexed p q I x
    · rw [flag_one h,flag_one ((indexed_per p q I x i).mpr h)]
    · rw [flag_zero h,flag_zero (mt (indexed_per p q I x i).mp h)]
  simp only [raise,aff x i,flag_eq]
  omega

theorem good_raise {P : Site → Prop} (good : Good b f)
    (ok : ∀ x, P x → SQuota (res b f) P x) : Good b (raise f P) := by
  intro x
  by_cases inP : P x
  · have q := ok x inP
    have := flag_add P (E x)
    have := flag_add P (W x)
    have := flag_add P (N x)
    have := flag_add P (S x)
    have := flag_one inP
    unfold At raise
    unfold SQuota res incoming at q
    omega
  · apply (good x).lift (by simp [raise,flag_zero inP])
    intro y _
    have := (flag_range P y).1
    unfold raise
    omega

theorem Offered.good (h : Offered (res b f) p q X Y dual I) (good : Good b f) :
    Good b (raise f (Indexed p q I)) := good_raise good (fun _ => h.quota)

def primary (p q : Nat) (Y : Site) (H : Signed) : Signed :=
  fun x => H (repOf p q x) - projection Y x

def secondary (p q : Nat) (X : Site) (L : Signed) : Signed :=
  fun x => projection X x - L (repOf p q x)

def Lex (F G : Signed) (x y : Site) : Prop :=
  F x ≤ F y ∧ (F x = F y → G x ≤ G y)

theorem allowed_iff {H L : Signed} :
    Allowed p q X Y I H L x y ↔
      Indexed p q I y ∧ Lex (primary p q Y H) (secondary p q X L) x y := by
  unfold Allowed Indexed Lex primary secondary
  exact and_congr_right fun _ => by omega

theorem affine_primary (p q : Nat) (Y : Site) (H : Signed) :
    Affine p q (fullSlope p q (neg Y)) (primary p q Y H) := by
  intro x i
  simp only [primary,rep_move,projection_move]
  simp only [fullSlope,projection,disp,neg,dot]
  grind

theorem affine_secondary (p q : Nat) (X : Site) (L : Signed) :
    Affine p q (fullSlope p q X) (secondary p q X L) := by
  intro x i
  simp only [secondary,rep_move,projection_move]
  simp only [fullSlope,projection,disp,dot]
  grind

/-- Two first-order label perturbations share the same primary affine
field. The secondary slopes have opposite signs in the double test. -/
theorem TotalOffer.affine (h : TotalOffer a p q X Y dual) :
    ∃ F G H : Signed, Affine p q (fullSlope p q (neg Y)) F ∧
      Affine p q (fullSlope p q X) G ∧ Affine p q (fullSlope p q (neg X)) H ∧
      (∀ x, SQuota a (Lex F G x) x) ∧
      (dual = true → ∀ x, SQuota a (Lex F H x) x) := by
  obtain ⟨F,⟨G,first⟩,last⟩ := h
  have second : ∃ H : Signed, dual = true → ∀ x,
      SQuota a (Lex (primary p q Y F) (secondary p q (neg X) H) x) x := by
    by_cases b : dual = true
    · obtain ⟨H,d⟩ := last b
      exact ⟨H,fun _ x => (d x trivial).mono (fun _ _ e => (allowed_iff.mp e).2)⟩
    · exact ⟨fun _ => 0,fun e => False.elim (b e)⟩
  obtain ⟨H,k⟩ := second
  exact ⟨_,_,_,affine_primary p q Y F,affine_secondary p q X G,affine_secondary p q (neg X) H,
    fun x => (first x trivial).mono (fun _ _ e => (allowed_iff.mp e).2),k⟩

end Arena.Point
