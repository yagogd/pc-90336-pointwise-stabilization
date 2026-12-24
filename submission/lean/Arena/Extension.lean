import Arena.Collar
namespace Arena

/-- An assignment of signed heights. The condition is imposed only on complete
five-site stars of a square. Values outside that square are ignored. -/
abbrev Signed := Site → Int
def Interior (r : Nat) (x : Site) : Prop := Box r x ∧ ∀ y, Adj x y → Box r y
def LocalPatch (b : Field) (r : Nat) (g : Signed) : Prop :=
  ∀ x, Interior r x →
    (b x : Int) + 4*g x ≤ g (E x) + g (W x) + g (N x) + g (S x) + 3
def Realized (b : Field) (r : Nat) (g : Signed) : Prop :=
  ∃ (v : Field) (c : Int), Stabilizer b v ∧ BoundedField v ∧
    ∀ x, Box r x → (v x : Int) + g x = c

theorem finite_signed_bound (g : Signed) (r : Nat) :
    ∃ G : Nat, ∀ x, Box r x → (g x).natAbs ≤ G := by
  have aux (xs : List Site) : ∃ K, ∀ x ∈ xs, (g x).natAbs ≤ K := by
    induction xs with
    | nil => exact ⟨0,fun _ e => by simp at e⟩
    | cons x xs ih =>
      obtain ⟨K,hK⟩ := ih
      refine ⟨max K (g x).natAbs,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl|e
      · omega
      · have := hK y e; omega
  obtain ⟨n,h⟩ := aux (fortSquare r)
  exact ⟨n,fun x hx => h _ ((mem_fortSquare ..).mpr hx)⟩

theorem Realized.local {b : Field} {r : Nat} {g : Signed}
    (h : Realized b r g) : LocalPatch b r g := by
  obtain ⟨v,c,hv,_,eq⟩ := h
  intro x hx
  have a := eq x hx.1
  have b1 := eq (E x) (hx.2 _ (.inl rfl))
  have b2 := eq (W x) (hx.2 _ (.inr (.inl rfl)))
  have b3 := eq (N x) (hx.2 _ (.inr (.inr (.inl rfl))))
  have b4 := eq (S x) (hx.2 _ (.inr (.inr (.inr rfl))))
  have h0 := hv x
  unfold incoming at h0
  omega

private theorem rim_budget {w : Field} {x y : Site} {n L : Nat} (e : Adj x y)
    (top : ∀ z, w z ≤ n) (hy : w y + L ≤ n) : incoming w x + L ≤ 4*n := by
  have := top (E x)
  have := top (W x)
  have := top (N x)
  have := top (S x)
  unfold incoming
  rcases e with rfl | rfl | rfl | rfl <;> omega

/-- Universal extension for a stable, not necessarily periodic, background admitting
no explosive addition. No constraints on a boundary point with a missing neighbour. -/
theorem patch_extension {b : Field} (hb : Stable b) (hne : ¬ Explosive b)
    {r : Nat} {g : Signed} (h : LocalPatch b r g) : Realized b r g := by
  obtain ⟨G,hG⟩ := finite_signed_bound g r
  obtain ⟨n,v,pl,low⟩ := simultaneous_collar hb hne r (8*G)
  have budget : 8*G ≤ n := by
    have hh := low (↑(r+1),0) (by simp [Rim,Box]; omega)
    omega
  let c : Int := (n:Int) - G
  let w : Field := fun x => if Box r x then (c - g x).toNat else v x
  have ins (x : Site) (hx : Box r x) : (w x:Int) + g x = c := by
    have := hG x hx
    unfold w c
    rw [ite_eq_left hx]
    omega
  have le (x : Site) : w x ≤ v x := by
    by_cases hx : Box r x
    · have h1 := ins x hx
      have h2 := hG x hx
      have h3 := pl.2.2 x hx
      unfold c at h1
      omega
    · simp [w,hx]
  have top (x : Site) : w x ≤ n := Nat.le_trans (le x) (pl.2.1 x)
  refine ⟨w,c,?_,⟨n,top⟩,ins⟩
  intro x
  by_cases hx : Box r x
  · have eq := ins x hx
    by_cases full : ∀ y, Adj x y → Box r y
    · have h0 := h x ⟨hx,full⟩
      have h1 := ins (E x) (full _ (.inl rfl))
      have h2 := ins (W x) (full _ (.inr (.inl rfl)))
      have h3 := ins (N x) (full _ (.inr (.inr (.inl rfl))))
      have h4 := ins (S x) (full _ (.inr (.inr (.inr rfl))))
      unfold incoming
      omega
    · have ex : ∃ y, Adj x y ∧ ¬ Box r y := by
        apply Classical.byContradiction
        intro hn
        exact full (fun y e => Classical.byContradiction (fun hno => hn ⟨y,e,hno⟩))
      obtain ⟨y,e,hy⟩ := ex
      have lo := low y ⟨box_near hx e,hy⟩
      have hinc := rim_budget (w:=w) (L:=8*G) e top (by have := le y; omega)
      have := hG x hx
      have := hb x
      unfold c at eq
      omega
  · rw [show w x = v x by simp [w,hx]]
    exact Nat.le_trans (Nat.add_le_add_left (incoming_mono le x) _) (pl.1 x)

theorem plane_patch {b : Field} (hb : Stable b) (r : Nat) (m : Int) :
    LocalPatch b r (fun x => m*x.1) := by
  intro x _
  simp only [E,W,N,S,Int.mul_add,Int.mul_sub,Int.mul_one]
  have := hb x
  omega

/-- For *every* stable background a single missing finite admissible patch
characterizes explosion. The square size and its integer values are unrestricted. -/
theorem all_patches_iff {b : Field} (hb : Stable b) :
    (∀ r g, LocalPatch b r g → Realized b r g) ↔ ¬ Explosive b := by
  constructor
  · intro ext he
    obtain ⟨D,hD⟩ := (explosive_iff_drop hb).mp he
    obtain ⟨v,c,hv,_,hw⟩ := ext 1 _ (plane_patch hb 1 (↑D+1))
    have h1 := hw O (by decide)
    have h2 := hw (E O) (by decide)
    have h3 := hD v hv (E O) (Or.inl rfl)
    simp only [E,O,Int.mul_zero,Int.zero_add,Int.mul_one] at h1 h2 h3
    omega
  · exact fun hn _ _ => patch_extension hb hn

theorem planes_alone_iff {b : Field} (hb : Stable b) :
    (∀ m : Nat, Realized b 1 (fun x => (m:Int)*x.1)) ↔ ¬ Explosive b := by
  constructor
  · intro ext he
    obtain ⟨D,hD⟩ := (explosive_iff_drop hb).mp he
    obtain ⟨v,c,hv,_,hw⟩ := ext (D+1)
    have h1 := hw O (by decide)
    have h2 := hw (E O) (by decide)
    have h3 := hD v hv (E O) (Or.inl rfl)
    simp only [E,O,Int.mul_zero,Int.zero_add,Int.mul_one] at h1 h2 h3
    omega
  · exact fun hn _ => patch_extension hb hn (plane_patch hb _ _)

end Arena
