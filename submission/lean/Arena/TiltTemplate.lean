import Arena.TiltAffine

/-! Periodic lower bounds on directed edge differences. Rational fields are
kept as integer numerators with a common strictly positive denominator. -/
namespace Arena.Slope

abbrev Template := Site → Site → Int

def ValidAt (b : Field) (l : Template) (x : Site) : Prop :=
  (b x : Int) ≤ l x (E x) + l x (W x) + l x (N x) + l x (S x) + 3

def Valid (b : Field) (l : Template) : Prop := ∀ x, ValidAt b l x

def TPeriodic (p q : Nat) (l : Template) : Prop :=
  ∀ x y i, Adj x y → l (moveBy p q i x) (moveBy p q i y) = l x y

def Fits (l : Template) (k : Int) (F : Signed) : Prop :=
  ∀ x y, Adj x y → k * l x y ≤ F y - F x

def Member (p q : Nat) (l : Template) (v : Site) (k : Int) : Prop :=
  ∃ h, Affine p q v h ∧ Fits l k h

def IntegerCell (p q : Nat) (l : Template) (v : Site) : Prop := Member p q l v 1

def differences (h : Signed) (x y : Site) := h y - h x

variable {b : Field} {l : Template} {f g : Signed} {p q : Nat} {v u : Site} {k d : Int}

theorem Good.differences (hf : Good b f) : Valid b (Slope.differences f) := by
  intro x; have := hf x; simp only [At,ValidAt,Slope.differences] at this ⊢; omega

theorem differences_fits (h : Signed) : Fits (differences h) 1 h := by
  intro x y _; simp [differences]

theorem Affine.differences (hf : Affine p q v f) : TPeriodic p q (Slope.differences f) := by
  intro x y i _; simp only [Slope.differences,hf _ _]; omega

theorem Fits.plus (hf : Fits l k f) (c : Int) : Fits l k (fun x => f x + c) := by
  intro x y e; have := hf x y e; dsimp only; omega

theorem Fits.min (hf : Fits l k f) (hg : Fits l k g) :
    Fits l k (fun x => min (f x) (g x)) := by
  intro x y e; have := hf x y e; have := hg x y e; dsimp only; omega

theorem Fits.max (hf : Fits l k f) (hg : Fits l k g) :
    Fits l k (fun x => max (f x) (g x)) := by
  intro x y e; have := hf x y e; have := hg x y e; dsimp only; omega

theorem Fits.scale (hf : Fits l k f) (hd : 0 ≤ d) :
    Fits l (d*k) (fun x => d * f x) := by
  intro x y e
  have h := Int.mul_le_mul_of_nonneg_left (hf x y e) hd
  rw [← Int.mul_assoc, Int.mul_sub] at h; exact h

theorem Fits.add (hf : Fits l k f) (hg : Fits l d g) :
    Fits l (k+d) (fun x => f x + g x) := by
  intro x y e
  have := hf x y e; have := hg x y e; dsimp only; rw [Int.add_mul]; omega

theorem round_step {a b k n : Int} (hk : 0 < k) (hle : k*n ≤ b-a) :
    n ≤ b / k - a / k := by
  have h1 := Int.emod_add_mul_ediv a k
  have h2 := Int.emod_add_mul_ediv b k
  have h3 := Int.emod_nonneg a (Int.ne_of_gt hk)
  have h4 := Int.emod_lt_of_pos b hk
  apply Int.le_of_not_gt; intro bad
  have h := Int.mul_le_mul_of_nonneg_left (show b/k-a/k+1 ≤ n by omega) (Int.le_of_lt hk)
  rw [Int.mul_add,Int.mul_sub,Int.mul_one] at h
  omega

theorem Fits.floor (hf : Fits l k f) (hk : 0 < k) : Fits l 1 (fun x => f x / k) := by
  intro x y e
  rw [Int.one_mul]
  exact round_step hk (hf x y e)

theorem Fits.at_site (hf : Fits l 1 f) (hl : ValidAt b l x) : At b f x := by
  have he := hf x _ (.inl rfl)
  have hw := hf x _ (.inr (.inl rfl))
  have hn := hf x _ (.inr (.inr (.inl rfl)))
  have hs := hf x _ (.inr (.inr (.inr rfl)))
  unfold ValidAt at hl; unfold At; omega

theorem Fits.good (hf : Fits l 1 f) (hl : Valid b l) : Good b f :=
  fun _ => hf.at_site (hl _)

theorem Fits.good_floor (hf : Fits l k f) (hk : 0 < k) (hl : Valid b l) :
    Good b (fun x => f x / k) := (hf.floor hk).good hl

theorem Affine.floor (h : Affine p q (times k v) f) (hk : 0 < k) :
    Affine p q v (fun x => f x / k) := by
  intro x i; dsimp only; rw [h]
  have e : dot (times k v) i = dot v i * k := by simp only [dot,times]; grind
  rw [e,Int.add_mul_ediv_right _ _ (Int.ne_of_gt hk)]

theorem Member.floor (hf : Member p q l (times k v) k) (hk : 0 < k) :
    IntegerCell p q l v := by
  obtain ⟨f,af,fit⟩ := hf
  exact ⟨_,af.floor hk,fit.floor hk⟩

theorem Member.scale (hf : Member p q l v k) (hd : 0 ≤ d) :
    Member p q l (times d v) (d*k) := by
  obtain ⟨f,af,fit⟩ := hf
  exact ⟨_,af.scale d,fit.scale hd⟩

theorem Member.add (hf : Member p q l v k) (hg : Member p q l u d) :
    Member p q l (shift v u) (k+d) := by
  obtain ⟨f,af,fit⟩ := hf
  obtain ⟨g,ag,hg⟩ := hg
  exact ⟨_,af.add ag,fit.add hg⟩

end Arena.Slope
