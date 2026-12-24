import Arena.Capacity
import Arena.Input
namespace Arena

def shift (x z : Site) : Site := (x.1 + z.1, x.2 + z.2)
def Period (b : Field) (z : Site) : Prop := ∀ x, b (shift x z) = b x

theorem shift_O (x : Site) : shift x O = x := by simp [shift,O]
theorem O_shift (x : Site) : shift O x = x := by simp [shift,O]
theorem shift_assoc (x y z : Site) : shift (shift x y) z = shift x (shift y z) := by
  simp [shift,Int.add_assoc]
theorem shift_comm (x y : Site) : shift x y = shift y x := by simp [shift,Int.add_comm]
theorem radius_add (x y : Site) : radius (shift x y) ≤ radius x + radius y := by
  unfold radius shift
  simp only
  omega
theorem radius_adj {x y : Site} (e : Adj x y) : radius y ≤ radius x + 1 := by
  rcases e with rfl | rfl | rfl | rfl <;> simp only [radius,E,W,N,S] <;> omega
theorem period_zero (b : Field) : Period b O := by intro x; rw [shift_O]
theorem Period.plus {b : Field} {z z' : Site} (p : Period b z) (q : Period b z') :
    Period b (shift z z') := by intro x; rw [← shift_assoc,q,p]

theorem Axial.period {b : Field} {p q : Nat} (h : Axial b p q) (i j : Int) :
    Period b (i * (p:Int),j * (q:Int)) := fun x => h x i j

theorem Axial.representative {b : Field} {p q : Nat} (h : Axial b p q)
    (hp : 0 < p) (hq : 0 < q) (x : Site) :
    ∃ r z, radius r ≤ p+q ∧ Period b z ∧ x = shift r z := by
  refine ⟨(residue x.1 p,residue x.2 q),_,?_,h.period (x.1/p) (x.2/q),?_⟩
  · have := residue_lt x.1 hp
    have := residue_lt x.2 hq
    simp only [radius]
    omega
  · simp only [shift, residue_expand _ hp, residue_expand _ hq]

theorem shift_inc (v : Field) (x z : Site) :
    incoming (fun y => v (shift y z)) x = incoming v (shift x z) := by
  have he : shift (E x) z = E (shift x z) := by simp [E,shift]; omega
  have hw : shift (W x) z = W (shift x z) := by simp [W,shift]; omega
  have hn : shift (N x) z = N (shift x z) := by simp [N,shift]; omega
  have hs : shift (S x) z = S (shift x z) := by simp [S,shift]; omega
  simp only [incoming,he,hw,hn,hs]

theorem stab_translate {b v : Field} (hv : Stabilizer b v) {z : Site} (hz : Period b z) :
    Stabilizer b (fun x => v (shift x z)) := by
  intro x
  have h := hv (shift x z)
  rw [hz] at h
  rw [shift_inc]
  exact h

theorem min_at {α : Type} (P : α → Prop) (f : α → Nat) (a : α) (ha : P a) :
    ∃ z, P z ∧ ∀ x, P x → f z ≤ f x := by
  suffices hh : ∀ n, (∃ x, P x ∧ f x ≤ n) → ∃ z, P z ∧ ∀ x, P x → f z ≤ f x from
    hh (f a) ⟨a,ha,Nat.le_refl _⟩
  intro n
  induction n with
  | zero =>
    rintro ⟨x,hx,h⟩
    exact ⟨x,hx,fun _ _ => Nat.le_trans h (Nat.zero_le _)⟩
  | succ n ih =>
    rintro ⟨x,hx,h⟩
    by_cases ex : ∃ y, P y ∧ f y ≤ n
    · exact ih ex
    refine ⟨x,hx,?_⟩
    intro y hy
    have : ¬ f y ≤ n := fun H => ex ⟨y,hy,H⟩
    omega

/-- Only periodic translations are allowed. The domain here is the full plane. -/
def Regular (b : Field) (T : Nat) (w : Field) : Prop :=
  ∀ x z, Period b z → w x ≤ w (shift x z) + T * radius z

def Envelope (b v : Field) (T : Nat) (w : Field) : Prop :=
  (∀ x, ∃ z, Period b z ∧ w x = v (shift x z) + T * radius z) ∧
  (∀ x z, Period b z → w x ≤ v (shift x z) + T * radius z)

theorem exists_envelope (b v : Field) (T : Nat) : ∃ w, Envelope b v T w := by
  have ex (x : Site) := min_at (Period b) (fun z => v (shift x z) + T * radius z) O (period_zero b)
  obtain ⟨a,h⟩ := Classical.axiomOfChoice ex
  exact ⟨fun x => v (shift x (a x)) + T * radius (a x),
         fun x => ⟨a x,(h x).1,rfl⟩,fun x => (h x).2⟩

theorem Envelope.le {b v w : Field} {T : Nat} (h : Envelope b v T w) (x : Site) :
    w x ≤ v x := by
  simpa [shift_O,radius,O,shift] using h.2 x O (period_zero b)

theorem Envelope.bounded {b v w : Field} {T M : Nat} (h : Envelope b v T w)
    (hv : ∀ x, v x ≤ M) : ∀ x, w x ≤ M := fun x => Nat.le_trans (h.le x) (hv x)

theorem Envelope.regular {b v w : Field} {T : Nat} (h : Envelope b v T w) :
    Regular b T w := by
  intro x z hz
  obtain ⟨d,hd,he⟩ := h.1 (shift x z)
  have hlo := h.2 x (shift z d) (hz.plus hd)
  rw [shift_assoc] at he
  have hmul := Nat.mul_le_mul_left T (radius_add z d)
  rw [Nat.mul_add] at hmul
  omega

theorem Envelope.stabilizes {b v w : Field} {T : Nat} (h : Envelope b v T w)
    (hv : Stabilizer b v) : Stabilizer b w := by
  intro x
  obtain ⟨z,hz,he⟩ := h.1 x
  have h1 := stab_shift (stab_translate hv hz) (T * radius z) x
  have h2 := incoming_mono (u:=w) (v:=fun y => v (shift y z) + T * radius z)
    (fun y => h.2 y z hz) x
  rw [he]
  exact Nat.le_trans (Nat.add_le_add_left h2 _) h1

end Arena
