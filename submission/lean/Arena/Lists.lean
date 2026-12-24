import Arena.Regularization
namespace Arena

theorem Adj.ne {x y : Site} (e : Adj x y) : x ≠ y := by
  rcases e with rfl | rfl | rfl | rfl <;> simp [E,W,N,S,Prod.ext_iff] <;> omega

/-- Sending n chips over a single edge costs 4n. No periodicity or stability premise. -/
theorem transfer_one {b : Field} {x y : Site} {n : Nat} (e : Adj x y)
    (h : Survives b x (4*n)) : Survives b y n := by
  obtain ⟨v,hv⟩ := h
  let f : Field := fun z => if z = x then 0 else n
  let w : Field := fun z => v z + f z
  have bal (z : Site) : incoming w z = incoming v z + incoming f z := by
    simp only [incoming,w]; omega
  have le (z : Site) : f z ≤ n := by unfold f; split <;> omega
  have top (z : Site) : incoming f z ≤ 4*n := by
    have := le (E z)
    have := le (W z)
    have := le (N z)
    have := le (S z)
    unfold incoming
    omega
  have save : incoming f y ≤ 3*n := by
    have := le (E y)
    have := le (W y)
    have := le (N y)
    have := le (S y)
    have zero : f x = 0 := by simp [f]
    unfold incoming
    rcases e.symm with rfl | rfl | rfl | rfl <;> omega
  refine ⟨w,?_⟩
  intro z
  rw [bal]
  have h0 := hv z
  have h1 := top z
  by_cases a : z = x
  · have ne := e.ne
    subst z
    simp only [w,f,add, ne,↓reduceIte] at h0 h1 ⊢
    omega
  · by_cases c : z = y
    · subst z
      simp only [w,f,add,a,↓reduceIte] at h0 save ⊢
      omega
    · simp only [w,f,add,a,c,↓reduceIte] at h0 h1 ⊢
      omega

theorem Survives.mono {b : Field} {s : Site} {m n : Nat} (h : Survives b s n)
    (le : m ≤ n) : Survives b s m := by
  obtain ⟨v,hv⟩ := h
  exact ⟨v,stab_mono (by intro x; unfold add; split <;> omega) hv⟩

theorem transfer_path (b : Field) (x : Site) (r m : Nat) (hr : radius x ≤ r) :
    (Survives b x (4^r*m) → Survives b O m) ∧
    (Survives b O (4^r*m) → Survives b x m) := by
  induction r generalizing x m with
  | zero =>
    unfold radius at hr
    have e : x = O := by apply Prod.ext <;> simp only [O] <;> omega
    subst x
    simp
  | succ r ih =>
    by_cases h : x = O
    · subst x
      have l : m ≤ 4^(r+1)*m := by
        have pos : 1 ≤ 4^(r+1) := Nat.pow_pos (by decide)
        simpa using Nat.mul_le_mul_right m pos
      exact ⟨fun s => s.mono l,fun s => s.mono l⟩
    obtain ⟨y,e,hy⟩ := closer h
    constructor
    · intro s
      apply (ih y m (by omega)).1
      apply transfer_one e
      rw [Nat.pow_succ',Nat.mul_assoc] at s
      exact s
    · intro s
      apply transfer_one e.symm
      apply (ih y (4*m) (by omega)).2
      rw [Nat.pow_succ,Nat.mul_assoc] at s
      exact s

def deposit : Field → List (Site × Nat) → Field
  | b, [] => b
  | b, (x,n)::xs => add (deposit b xs) x n
def price : List (Site × Nat) → Nat
  | [] => 0
  | (x,n)::xs => 4^(radius x)*n + price xs

theorem deposit_comm (b : Field) (s : Site) (m : Nat) (xs : List (Site × Nat)) :
    deposit (add b s m) xs = add (deposit b xs) s m := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [deposit,ih,deposit]
    funext x
    unfold add
    omega

theorem transfer_list (b : Field) (xs : List (Site × Nat)) (h : Survives b O (price xs)) :
    ∃ v, Stabilizer (deposit b xs) v := by
  induction xs generalizing b with
  | nil =>
    have eq : add b O 0 = b := by funext x; simp [add]
    unfold Survives at h
    rw [price,eq] at h
    exact h
  | cons a xs ih =>
    obtain ⟨x,n⟩ := a
    let m := 4^(radius x)*n
    have sh : Survives (add b O m) O (price xs) := by
      have eq : add b O (price ((x,n)::xs)) = add (add b O m) O (price xs) := by
        funext z
        unfold m
        simp only [add,price]
        split <;> omega
      unfold Survives at *
      rw [eq] at h
      exact h
    have hh := ih _ sh
    rw [deposit_comm] at hh
    exact (transfer_path (deposit b xs) x (radius x) n (Nat.le_refl _)).2 hh

theorem explosive_iff_some_list (b : Field) :
    Explosive b ↔ ∃ xs, Explodes (deposit b xs) := by
  constructor
  · rintro ⟨m,_,h⟩
    exact ⟨[(O,m)],h⟩
  · rintro ⟨xs,h⟩
    refine ⟨price xs + 1, Nat.succ_pos _, explodes_iff.mpr ?_⟩
    intro hv
    exact explodes_iff.mp h (transfer_list b xs (Survives.mono hv (Nat.le_succ _)))

theorem deposit_le (b : Field) (xs : List (Site × Nat)) (x : Site) : b x ≤ deposit b xs x := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih => rw [deposit,add]; omega

theorem deposit_outside (b : Field) (xs : List (Site × Nat)) (x : Site)
    (h : ∀ a ∈ xs, a.1 ≠ x) : deposit b xs x = b x := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have ne := h a (by simp)
    simp only [deposit,add,Ne.symm ne,↓reduceIte,Nat.add_zero]
    exact ih (fun z hz => h z (by simp [hz]))

/-- Covers zero masses, repetitions and the empty list. -/
theorem bounded_of_list {b : Field} (hb : Stable b) (xs : List (Site × Nat))
    (h : ¬ Explodes (deposit b xs)) : ∃ K : Nat, ∀ x t, count (deposit b xs) t x ≤ K := by
  obtain ⟨v,hv⟩ := no_explosion_iff.mp h
  let K := ((xs.map (fun a => v a.1))).sum
  have ok : ∀ x, K < v x → deposit b xs x ≤ 3 := by
    intro x hlt
    rw [deposit_outside]
    · exact hb x
    intro a ha he
    have hm : v x ∈ xs.map (fun t => v t.1) :=
      List.mem_map.mpr ⟨a,ha,by rw [he]⟩
    have aux (l : List Nat) (n : Nat) (hn : n ∈ l) : n ≤ l.sum := by
      induction l with
      | nil => simp at hn
      | cons a l ih =>
        rw [List.sum_cons]
        rcases List.mem_cons.mp hn with e|e
        · omega
        · have := ih e; omega
    exact (Nat.not_lt_of_ge (aux _ _ hm)) hlt
  exact ⟨K,fun x t => Nat.le_trans (least_action (stab_truncate hv K ok) t x)
    (Nat.min_le_right _ _)⟩

theorem gradient_of_mass {b : Field} {p q m : Nat} (hp : 0 < p) (hq : 0 < q)
    (per : Axial b p q) (hb : Stable b) (he : Explodes (add b O m)) :
    GradientBound b (4^(p+q)*m - 1) := by
  intro x v hv y ey
  obtain ⟨r,z,hr,hz,eq⟩ := per.representative hp hq x
  have hem : Explodes (add b r (4^(p+q)*m)) := by
    apply explodes_iff.mpr
    intro hs
    exact explodes_iff.mp he ((transfer_path b r (p+q) m hr).1 hs)
  have bd := drop_of_explosion hb hem _ (stab_translate hv hz)
  subst x
  rcases ey with rfl | rfl | rfl | rfl
  · have e : E (shift r z) = shift (E r) z := by simp [shift,E]; omega
    rw [e]; exact bd _ (Or.inl rfl)
  · have e : W (shift r z) = shift (W r) z := by simp [shift,W]; omega
    rw [e]; exact bd _ (Or.inr (Or.inl rfl))
  · have e : N (shift r z) = shift (N r) z := by simp [shift,N]; omega
    rw [e]; exact bd _ (Or.inr (Or.inr (Or.inl rfl)))
  · have e : S (shift r z) = shift (S r) z := by simp [shift,S]; omega
    rw [e]; exact bd _ (Or.inr (Or.inr (Or.inr rfl)))

theorem explosive_iff_gradient {b : Field} {p q : Nat} (hp : 0 < p) (hq : 0 < q)
    (per : Axial b p q) (hb : Stable b) :
    Explosive b ↔ ∃ D, GradientBound b D := by
  constructor
  · rintro ⟨m,_,he⟩
    exact ⟨_,gradient_of_mass hp hq per hb he⟩
  · rintro ⟨D,h⟩
    exact (explosive_iff_drop hb).mpr ⟨D,h O⟩
end Arena
