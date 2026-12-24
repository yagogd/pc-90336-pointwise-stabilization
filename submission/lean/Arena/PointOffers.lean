import Arena.PointFront

/-! Common-height labels and tied extrema for forbidden offers.
The same residual classes and upper heights are used in both tests.
Only the secondary lower labels depend on the orientation. -/
namespace Arena.Point

variable {b : Field} {P Q : Site → Prop} {p q : Nat} {n x y z X Y : Site}

open scoped Classical in
noncomputable def off (P : Site → Prop) : Field := fun x => if P x then 0 else 1

def Quota (b : Field) (P : Site → Prop) (x : Site) : Prop :=
  b x + incoming (off P) x ≤ 3

theorem quota_fort {F : Region} (fort : Fort b F) (hx : F x = true) :
    Quota b (fun y => F y = true) x := by
  have e : off (fun y => F y = true) = outside F := by
    funext y
    by_cases h : F y = true <;> simp [off,outside,h]
  simpa only [Quota,e] using fort.2 x hx

theorem quota_supported (h : ∀ x, P x → Quota b P x) : Supported b P := by
  classical
  intro x hx
  let F : Region := fun x => decide (P x)
  have e (y : Site) : F y = true ↔ P y := by simp [F]
  have eq : outside F = off P := by
    funext y
    by_cases c : P y <;> simp [outside,off,F,c]
  have f : Fort b F := by
    refine ⟨⟨x,(e x).mpr hx⟩,?_⟩
    intro y hy
    rw [eq]
    exact h _ ((e y).mp hy)
  exact ⟨F,f,(e x).mpr hx,fun y _ hy => (e y).mp hy⟩

theorem Quota.mono (h : Quota b P x) (incl : ∀ y, Adj x y → P y → Q y) :
    Quota b Q x := by
  have cmp (y : Site) (a : Adj x y) : off Q y ≤ off P y := by
    by_cases hy : P y
    · simp [off,hy,incl y a hy]
    · simp only [off,ite_eq_right hy]; split <;> omega
  apply Nat.le_trans _ h
  apply Nat.add_le_add_left
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (cmp (E x) (.inl rfl)) (cmp (W x) (.inr (.inl rfl))))
    (cmp (N x) (.inr (.inr (.inl rfl))))) (cmp (S x) (.inr (.inr (.inr rfl))))

theorem Quota.move (per : Axial b p q) {i : Site} (h : Quota b P (moveBy p q i x)) :
    Quota b (fun y => P (moveBy p q i y)) x := by
  have e : off (fun y => P (moveBy p q i y)) = fun y => off P (shift y (disp p q i)) := by
    funext y
    rfl
  unfold Quota at *
  rw [e,shift_inc]
  rw [show b (moveBy p q i x) = b x from per x i.1 i.2] at h
  exact h

theorem rep_move (p q : Nat) (i x : Site) :
    repOf p q (moveBy p q i x) = repOf p q x := by
  simp only [repOf,moveBy,residue,Int.add_mul_emod_self_right]

def Capped (P : Site → Prop) (n : Site) : Prop := ∃ B : Int, ∀ x, P x → projection n x ≤ B
def Floored (P : Site → Prop) (n : Site) : Prop := ∃ B : Int, ∀ x, P x → B ≤ projection n x

theorem Capped.flip (h : Capped P n) : Floored P (neg n) := by
  obtain ⟨B,hB⟩ := h
  exact ⟨-B,fun x hx => by have := hB _ hx; rw [projection_neg]; omega⟩

theorem Floored.flip (h : Floored P n) : Capped P (neg n) := by
  obtain ⟨B,hB⟩ := h
  exact ⟨-B,fun x hx => by have := hB _ hx; rw [projection_neg]; omega⟩

theorem Capped.mono (h : Capped P n) (incl : ∀ y, Q y → P y) : Capped Q n := by
  obtain ⟨B,hB⟩ := h
  exact ⟨B,fun x hx => hB x (incl x hx)⟩

theorem Floored.mono (h : Floored P n) (incl : ∀ y, Q y → P y) : Floored Q n := by
  obtain ⟨B,hB⟩ := h
  exact ⟨B,fun x hx => hB x (incl x hx)⟩

/-- On each occupied residue one site attains the largest value. -/
private theorem heights (P : Site → Prop) (p q : Nat) (f : Site → Int) (B : Int)
    (bound : ∀ x, P x → f x ≤ B) :
    ∃ H : Site → Int, (∀ x, P x → f x ≤ H (repOf p q x)) ∧
      ∀ x, P x → ∃ z, P z ∧ repOf p q z = repOf p q x ∧ f z = H (repOf p q x) := by
  have ex (r : Site) : ∃ h : Int, ∀ x, P x → repOf p q x = r →
      f x ≤ h ∧ ∃ z, P z ∧ repOf p q z = r ∧ f z = h := by
    by_cases hit : ∃ y, P y ∧ repOf p q y = r
    · obtain ⟨y,hy⟩ := hit
      obtain ⟨z,hz,least⟩ := min_at (fun u => P u ∧ repOf p q u = r)
        (fun u => (B-f u).toNat) y hy
      refine ⟨f z,?_⟩
      intro x hx rx
      have := bound z hz.1
      have := bound x hx
      have := least x ⟨hx,rx⟩
      exact ⟨by omega,z,hz.1,hz.2,rfl⟩
    · exact ⟨0,fun x hx rx => False.elim (hit ⟨x,hx,rx⟩)⟩
  obtain ⟨H,h⟩ := Classical.axiomOfChoice ex
  exact ⟨H,fun x hx => (h _ x hx rfl).1,fun x hx => (h _ x hx rfl).2⟩

/-- The selected incidence must not increase the primary height beyond
the destination label. At equality the secondary lower bound is required. -/
def Allowed (p q : Nat) (X Y : Site) (I : Site → Prop) (H L : Site → Int) (x y : Site) : Prop :=
  I (repOf p q y) ∧
    H (repOf p q x) + (projection Y y - projection Y x) ≤ H (repOf p q y) ∧
    (H (repOf p q x) + (projection Y y - projection Y x) = H (repOf p q y) →
      L (repOf p q y) ≤ L (repOf p q x) + (projection X y - projection X x))

def SideOffer (b : Field) (p q : Nat) (X Y : Site) (I : Site → Prop)
    (H : Site → Int) : Prop :=
  ∃ L : Site → Int, ∀ x, I (repOf p q x) → Quota b (Allowed p q X Y I H L x) x

def ReverseOffer (b : Field) (p q : Nat) (X Y : Site) (dual : Bool) : Prop :=
  ∃ (I : Site → Prop) (H : Site → Int), (∃ x, I (repOf p q x)) ∧
    SideOffer b p q X Y I H ∧ (dual = true → SideOffer b p q (neg X) Y I H)

def armBudget (p q : Nat) (Y : Site) : Nat :=
  ((residuesBox p q).length+1) * (radius Y+1)

private theorem side_marks (per : Axial b p q) (hp : 0 < p) (hq : 0 < q)
    (floor : Floored P X) (I : Site → Prop) (H : Site → Int)
    (top : ∀ x, P x → projection Y x ≤ H (repOf p q x))
    (mark : ∀ x, I (repOf p q x) →
      ∃ z, P z ∧ repOf p q z = repOf p q x ∧ projection Y z = H (repOf p q x))
    (zone : ∀ x, P x → I (repOf p q x) → projection Y x = H (repOf p q x) →
       Quota b P x ∧ ∀ y, Adj x y → P y → I (repOf p q y)) :
    SideOffer b p q X Y I H := by
  obtain ⟨B,lower⟩ := floor
  let T (u : Site) := P u ∧ projection Y u = H (repOf p q u)
  obtain ⟨M,down,hit⟩ := heights T p q (fun u => -projection X u) (-B)
      (fun x hx => by have := lower _ hx.1; omega)
  let L (r : Site) := -M r
  refine ⟨L,?_⟩
  intro x hx
  obtain ⟨u,hu,ru,first⟩ := mark x hx
  have tu : T u := ⟨hu, by rw [ru]; exact first⟩
  obtain ⟨z,hz,rz,last⟩ := hit u tu
  have ez := rz.trans ru
  have iz : I (repOf p q z) := ez.symm ▸ hx
  obtain ⟨quota,keep⟩ := zone z hz.1 iz hz.2
  obtain ⟨i,ei⟩ := same_rep hp hq ez.symm
  have zl : projection X z = L (repOf p q x) := by
    unfold L
    rw [ru] at last
    omega
  have zh : projection Y z = H (repOf p q x) := hz.2.trans (congrArg H ez)
  subst z
  apply (Quota.move per quota).mono
  intro y adj hy
  have m := keep _ (adj_move adj p q i) hy
  have g := top _ hy
  rw [rep_move] at m g
  rw [projection_move] at zh zl g
  refine ⟨m,by omega,?_⟩
  intro tie
  have act : T (moveBy p q i y) := ⟨hy,by rw [projection_move,rep_move]; omega⟩
  have d := down _ act
  rw [projection_move,rep_move] at d
  change -M (repOf p q y) ≤ _
  omega

/-- From a point with sufficient headroom, extract one or two offer
families with common primary labels. The component may be infinite. -/
theorem reverse_offer (per : Axial b p q) (hp : 0 < p) (hq : 0 < q) {dual : Bool}
    (root : P z) (ceiling : Capped P Y) (floor : Floored P X)
    (last : dual = true → Capped P X)
    (quota : ∀ x, P x → projection Y z - armBudget p q Y + radius Y ≤ projection Y x →
      Quota b P x) : ReverseOffer b p q X Y dual := by
  obtain ⟨M,high⟩ := ceiling
  obtain ⟨H,top,attain⟩ := heights P p q (projection Y) M high
  let D := radius Y+1
  let code (r : Site) := (projection Y z - H r).toNat / D
  have hv : Axial (periodicLabels p q code) p q := periodicLabels_axial p q code
  obtain ⟨k,small,gap'⟩ := missing_label hv hp hq
  have gap (x : Site) : code (repOf p q x) ≠ k := gap' x
  let I (r : Site) := (∃ x, P x ∧ repOf p q x = r) ∧ code r < k
  have base : I (repOf p q z) := by
    have a := top z root
    have e : code (repOf p q z) = 0 := by
      unfold code
      rw [show (projection Y z - H (repOf p q z)).toNat = 0 by omega]
      simp
    have := gap z
    exact ⟨⟨_,root,rfl⟩,by omega⟩
  have mark (x : Site) (hx : I (repOf p q x)) :
      ∃ u, P u ∧ repOf p q u = repOf p q x ∧ projection Y u = H (repOf p q x) := by
    obtain ⟨v,hv,eq⟩ := hx.1
    rw [← eq]
    exact attain v hv
  have zone (x : Site) (hx : P x) (keep : I (repOf p q x))
      (right : projection Y x = H (repOf p q x)) :
      Quota b P x ∧ ∀ y, Adj x y → P y → I (repOf p q y) := by
    have pos : 0 < D := Nat.succ_pos _
    have d := (Nat.div_lt_iff_lt_mul pos).mp keep.2
    have kB := Nat.mul_le_mul_right D small
    change (projection Y z - H (repOf p q x)).toNat < k*D at d
    constructor
    · apply quota x hx
      unfold armBudget
      rw [Nat.succ_mul]
      change projection Y z - ((↑((residuesBox p q).length*D + D) : Int)) + ↑(radius Y) ≤ _
      have : D = radius Y+1 := rfl
      omega
    · intro y adj hy
      have step := projection_step Y adj.symm
      have := top y hy
      have j : code (repOf p q y) < k+1 := by
        apply (Nat.div_lt_iff_lt_mul pos).mpr
        rw [Nat.succ_mul]
        have : D = radius Y+1 := rfl
        omega
      exact ⟨⟨y,hy,rfl⟩,Nat.lt_of_le_of_ne (Nat.le_of_lt_succ j) (gap y)⟩
  exact ⟨I,H,⟨z,base⟩,side_marks per hp hq floor I H top mark zone,
    fun e => side_marks per hp hq (last e).flip I H top mark zone⟩

theorem recurrent_of_no_offer {dual : Bool} (per : Axial b p q)
    (hp : 0 < p) (hq : 0 < q) (none : ¬ ReverseOffer b p q X Y dual) :
    Recurrent b := by
  intro F fort r
  apply Classical.byContradiction
  intro fin
  have bound (z : Site) (hz : F z = true) : radius z ≤ r :=
    Nat.le_of_not_gt (fun e => fin ⟨z,hz,e⟩)
  have cap (n : Site) : Capped (fun x => F x = true) n := by
    obtain ⟨B,h⟩ := bound_list (fun x => (projection n x).toNat) (fortSquare r)
    exact ⟨B,fun x hx => by have := h x (radius_mem (bound x hx)); omega⟩
  have floor : Floored (fun x => F x = true) X := by
    obtain ⟨B,h⟩ := cap (neg X)
    exact ⟨-B,fun x hx => by have e := h _ hx; rw [projection_neg] at e; omega⟩
  obtain ⟨z,hz⟩ := fort.1
  exact none (reverse_offer per hp hq hz (cap Y) floor (fun _ => cap X)
      (fun _ hx _ => quota_fort fort hx))

end Arena.Point
