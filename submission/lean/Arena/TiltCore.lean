import Arena.Ring

/-!
Signed admissible functions and their local closure. Boundedness from above is
enough. Negating and shifting gives the exact stabilizer of the background,
without any sign restriction on the residual. No computability is inferred from
the extremal functions below.
-/
namespace Arena.Slope

def At (b : Field) (h : Signed) (x : Site) : Prop :=
  (b x : Int) + 4*h x ≤ h (E x) + h (W x) + h (N x) + h (S x) + 3

def Good (b : Field) (h : Signed) : Prop := ∀ x, At b h x

def Upper (h : Signed) : Prop := ∃ A : Int, ∀ x, h x ≤ A

def Physical (b : Field) (h : Signed) : Prop := Good b h ∧ Upper h

def Held (b : Field) (h : Signed) : Prop := Physical b h ∧ h O = 0

def Local (b : Field) (f : Signed) : Prop :=
  ∀ r : Nat, ∃ h : Signed, Physical b h ∧ ∀ x, radius x ≤ r → h x = f x

def vec (x y : Site) : Site := (y.1-x.1,y.2-x.2)
def times (n : Int) (x : Site) : Site := (n*x.1,n*x.2)
def dot (a x : Site) : Int := a.1*x.1 + a.2*x.2

@[simp] theorem dot_zero (a : Site) : dot a O = 0 := by simp [dot,O]
@[simp] theorem times_zero (a : Site) : times 0 a = O := by simp [times,O]
@[simp] theorem plus_vec (x y : Site) : shift x (vec x y) = y := by
  apply Prod.ext <;> simp only [vec,shift] <;> omega
@[simp] theorem vec_shift (x z : Site) : vec x (shift x z) = z := by
  apply Prod.ext <;> simp only [vec,shift] <;> omega
theorem times_add (i j : Int) (x : Site) :
    times (i+j) x = shift (times i x) (times j x) := by
  simp [times,shift,Int.add_mul]
@[simp] theorem times_one (a : Site) : times 1 a = a := by simp [times]
theorem dot_shift (a x z : Site) : dot a (shift x z) = dot a x + dot a z := by
  simp only [dot,shift,Int.mul_add]; omega
theorem dot_times (a x : Site) (i : Int) : dot a (times i x) = i * dot a x := by
  simp only [dot,times]; grind
theorem dot_vec (a x y : Site) : dot a (vec x y) = dot a y - dot a x := by
  simp only [dot,vec,Int.mul_sub]; omega
theorem vec_rad (x z : Site) : radius (vec x z) ≤ radius x + radius z := by
  simp only [radius,vec]; omega
theorem adj_shift {x y : Site} (e : Adj x y) (z : Site) : Adj (shift x z) (shift y z) := by
  rcases e with rfl|rfl|rfl|rfl
  · exact .inl (by simp [shift,E]; omega)
  · exact .inr (.inl (by simp [shift,W]; omega))
  · exact .inr (.inr (.inl (by simp [shift,N]; omega)))
  · exact .inr (.inr (.inr (by simp [shift,S]; omega)))

theorem exists_positive {a : Site} (ha : a ≠ O) : ∃ x, 0 < dot a x := by
  by_cases h : a.1 = 0
  · have : a.2 ≠ 0 := fun e => ha (Prod.ext h e)
    by_cases h2 : a.2 > 0
    · exact ⟨N O,by simpa [dot,N,O]⟩
    · exact ⟨S O,by simp [dot,S,O]; omega⟩
  · by_cases h1 : a.1 > 0
    · exact ⟨E O,by simpa [dot,E,O]⟩
    · exact ⟨W O,by simp [dot,W,O]; omega⟩

theorem unbounded_dot {a : Site} (ha : a ≠ O) (A : Int) : ∃ x, A < dot a x := by
  obtain ⟨x,hx⟩ := exists_positive ha
  refine ⟨times (A.natAbs+1 : Int) x,?_⟩
  rw [dot_times]
  have aux := Int.mul_le_mul_of_nonneg_left (show 1 ≤ dot a x by omega)
    (show 0 ≤ (A.natAbs : Int)+1 by omega)
  omega

variable {b : Field} {f g h w : Signed} {x y z : Site} {p q D : Nat}

theorem At.lift (hx : At b h x) (eq : w x = h x)
    (ge : ∀ y, Adj x y → h y ≤ w y) : At b w x := by
  have := ge _ (.inl rfl)
  have := ge _ (.inr (.inl rfl))
  have := ge _ (.inr (.inr (.inl rfl)))
  have := ge _ (.inr (.inr (.inr rfl)))
  unfold At at *
  omega

theorem Good.join (hf : Good b f) (hg : Good b g) : Good b (fun x => max (f x) (g x)) := by
  intro x
  by_cases hc : g x ≤ f x
  · exact (hf x).lift (Int.max_eq_left hc) (fun _ _ => Int.le_max_left ..)
  · exact (hg x).lift (Int.max_eq_right (by omega)) (fun _ _ => Int.le_max_right ..)

theorem Good.plus (hf : Good b f) (c : Int) : Good b (fun x => f x + c) := by
  intro x; have := hf x; simp only [At] at this ⊢; omega

theorem Good.tilt (hf : Good b f) (a : Site) : Good b (fun x => f x + dot a x) := by
  intro x; have := hf x
  simp only [At,dot,E,W,N,S,Int.mul_add,Int.mul_sub,Int.mul_one] at this ⊢
  omega

theorem Good.move (hf : Good b f) (hz : Period b z) : Good b (fun x => f (shift x z)) := by
  intro x
  have hx := hf (shift x z)
  rw [At,hz] at hx
  simpa only [At,E,W,N,S,shift,Int.sub_eq_add_neg,Int.add_assoc,
    Int.add_comm,Int.add_left_comm] using hx

theorem Good.zero (hb : Stable b) : Good b (fun _ => 0) := by
  intro x; have := hb x; simp only [At]; omega

theorem Physical.zero (hb : Stable b) : Physical b (fun _ => 0) :=
  ⟨Good.zero hb,0,fun _ => Int.le_refl _⟩

theorem Held.zero (hb : Stable b) : Held b (fun _ => 0) := ⟨Physical.zero hb,rfl⟩

theorem Physical.plus (hf : Physical b f) (c : Int) : Physical b (fun x => f x + c) := by
  obtain ⟨A,hA⟩ := hf.2
  exact ⟨hf.1.plus c,A+c,fun x => Int.add_le_add_right (hA x) c⟩

theorem Physical.move (hf : Physical b f) (hz : Period b z) :
    Physical b (fun x => f (shift x z)) := by
  obtain ⟨A,hA⟩ := hf.2
  exact ⟨hf.1.move hz,A,fun _ => hA _⟩

theorem Physical.join (hf : Physical b f) (hg : Physical b g) :
    Physical b (fun x => max (f x) (g x)) := by
  obtain ⟨A,hA⟩ := hf.2
  obtain ⟨B,hB⟩ := hg.2
  exact ⟨hf.1.join hg.1,max A B,fun x => by have := hA x; have := hB x; dsimp; omega⟩

theorem Physical.hold (hf : Physical b f) : Held b (fun x => f x - f O) :=
  ⟨by simpa only [Int.sub_eq_add_neg] using hf.plus (-f O),by simp⟩

theorem Held.join (hf : Held b f) (hg : Held b g) :
    Held b (fun x => max (f x) (g x)) :=
  ⟨hf.1.join hg.1,by simp [hf.2,hg.2]⟩

theorem Physical.stabilizer (hf : Physical b f) :
    ∃ (v : Field) (A : Int), Stabilizer b v ∧ ∀ x, (v x : Int) + f x = A := by
  obtain ⟨A,hA⟩ := hf.2
  let v : Field := fun x => (A-f x).toNat
  have eq (x : Site) : (v x : Int) + f x = A := by have := hA x; unfold v; omega
  refine ⟨v,A,?_,eq⟩
  intro x
  have ha := hf.1 x
  have := eq x
  have := eq (E x)
  have := eq (W x)
  have := eq (N x)
  have := eq (S x)
  unfold At at ha
  unfold incoming
  omega

theorem of_stabilizer {v : Field} (hv : Stabilizer b v) (A : Int) :
    Physical b (fun x => A - v x) := by
  refine ⟨?_,A,fun _ => by dsimp; omega⟩
  intro x
  have := hv x
  simp only [At]; unfold incoming at this; omega

theorem Physical.local (hf : Physical b f) : Local b f := fun _ => ⟨f,hf,fun _ _ => rfl⟩

theorem Local.good (hf : Local b f) : Good b f := by
  intro x
  obtain ⟨g,hg,e⟩ := hf (radius x+1)
  exact (hg.1 x).lift (e x (by omega)).symm (fun y he => Int.le_of_eq (e y (radius_adj he)))

theorem Local.plus (hf : Local b f) (c : Int) : Local b (fun x => f x + c) := by
  intro r; obtain ⟨g,hg,eq⟩ := hf r
  exact ⟨_,hg.plus c,fun x hx => by dsimp; rw [eq x hx]⟩

theorem Local.join (hf : Local b f) (hg : Local b g) :
    Local b (fun x => max (f x) (g x)) := by
  intro r
  obtain ⟨u,hu,eu⟩ := hf r
  obtain ⟨v,hv,ev⟩ := hg r
  exact ⟨_,hu.join hv,fun x hx => by dsimp; rw [eu x hx,ev x hx]⟩

theorem Local.move (hf : Local b f) (hz : Period b z) :
    Local b (fun x => f (shift x z)) := by
  intro r
  obtain ⟨u,hu,eu⟩ := hf (r+radius z)
  exact ⟨_,hu.move hz,fun x hx => eu _ (Nat.le_trans (radius_add x z)
    (Nat.add_le_add_right hx _))⟩

theorem local_iff (hb : Stable b) : Local b f ↔ ∀ r, Realized b r f := by
  constructor
  · intro l r
    obtain ⟨u,hu,eu⟩ := l (2*r)
    obtain ⟨G,hG⟩ := finite_signed_bound f r
    have c0 : Good b (fun _ => -(G:Int)) := by
      intro x; have := hb x; simp only [At]; omega
    have ht := hu.join (f:=u) (g:=fun _ => -(G:Int)) ⟨c0,-(G:Int),fun _ => Int.le_refl _⟩
    obtain ⟨v,A,hv,eq⟩ := ht.stabilizer
    refine ⟨v,A,hv,⟨(A+G).toNat,fun x => ?_⟩,?_⟩
    · have := eq x; omega
    · intro x hx
      have e := eu x (by unfold Box at hx; unfold radius; omega)
      have := hG x hx
      have := eq x
      omega
  · intro l r
    obtain ⟨v,A,hv,_,eq⟩ := l r
    exact ⟨_,of_stabilizer hv A,fun x hx => by
      have := eq x (by unfold radius at hx; unfold Box; omega); omega⟩

theorem Local.gradient (hf : Local b f) (hd : GradientBound b D) (e : Adj x y) :
    f y ≤ f x + (D:Int) := by
  obtain ⟨u,hu,eu⟩ := hf (radius x+1)
  obtain ⟨v,A,hv,eq⟩ := hu.stabilizer
  have := eq x
  have := eq y
  have := eu x (by omega)
  have := eu y (radius_adj e)
  have := hd x v hv y e
  omega

def SlopeBound (h : Signed) (D : Nat) : Prop :=
  ∀ x y, Adj x y → h y ≤ h x + (D:Int)

theorem Local.slope (hf : Local b f) (hd : GradientBound b D) : SlopeBound f D :=
  fun _ _ e => hf.gradient hd e

theorem SlopeBound.drift (ha : SlopeBound h D) (x z : Site) :
    h (shift x z) ≤ h x + (D * radius z : Nat) := by
  suffices hh : ∀ r y, radius y = r → h (shift y x) ≤ h x + (D * r : Nat) by
    rw [shift_comm]; exact hh _ _ rfl
  intro r
  induction r with
  | zero =>
    intro y hy
    unfold radius at hy
    have e : y = O := by apply Prod.ext <;> simp only [O] <;> omega
    subst y; simp [O_shift]
  | succ r ih =>
    intro y hy
    obtain ⟨z,e,hz⟩ := closer (x:=y) (by intro eq; subst y; simp [radius,O] at hy)
    have := ih z (by omega)
    have := ha _ _ (adj_shift e.symm x)
    rw [Nat.mul_succ]
    omega

theorem SlopeBound.close (ha : SlopeBound h D) (x y : Site) :
    h y ≤ h x + (D * radius (vec x y) : Nat) := by
  simpa using ha.drift x (vec x y)

theorem SlopeBound.origin (ha : SlopeBound h D) (y : Site) :
    h y ≤ h O + (D * radius y : Nat) := by simpa [O_shift] using ha.drift O y

end Arena.Slope
