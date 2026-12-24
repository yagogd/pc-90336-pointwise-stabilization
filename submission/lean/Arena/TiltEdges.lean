import Arena.TiltTangent

/-! A finite transversal of directed edges and arithmetic for fractions.
The finite transversal includes all four directions even if periods are one. -/
namespace Arena.Slope

abbrev Edge := Site × Site

def edges (p q : Nat) : List Edge :=
  (residuesBox p q).flatMap fun x => [(x,E x),(x,W x),(x,N x),(x,S x)]

def pull (p q : Nat) (i : Site) (a : Edge) : Edge :=
  (moveBy p q i a.1,moveBy p q i a.2)

variable {p q : Nat} {s t x y v w : Site} {F H : Signed} {l : Template} {k d : Int}

theorem edges_adj {a : Edge} (ha : a ∈ edges p q) : Adj a.1 a.2 := by
  obtain ⟨x,_,e⟩ := List.mem_flatMap.mp ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at e
  rcases e with rfl|rfl|rfl|rfl <;> simp [Adj]

theorem edges_rep (hp : 0 < p) (hq : 0 < q) (e : Adj x y) :
    ∃ a ∈ edges p q, ∃ i, pull p q i a = (x,y) := by
  let r := repOf p q x
  let i := cell p q x
  have rmem := repOf_mem hp hq x
  have eq := move_rep hp hq x
  obtain ⟨a,c,g,h⟩ := move_succ p q i r
  change moveBy p q i r = x at eq
  rcases e with rfl|rfl|rfl|rfl
  · exact ⟨(r,E r),List.mem_flatMap.mpr ⟨r,rmem,by simp⟩,i,by simp only [pull,← a,eq]⟩
  · exact ⟨(r,W r),List.mem_flatMap.mpr ⟨r,rmem,by simp⟩,i,by simp only [pull,← c,eq]⟩
  · exact ⟨(r,N r),List.mem_flatMap.mpr ⟨r,rmem,by simp⟩,i,by simp only [pull,← g,eq]⟩
  · exact ⟨(r,S r),List.mem_flatMap.mpr ⟨r,rmem,by simp⟩,i,by simp only [pull,← h,eq]⟩

theorem edges_all (hp : 0 < p) (hq : 0 < q) (P : Site → Site → Prop)
    (inv : ∀ x y i, Adj x y → P x y → P (moveBy p q i x) (moveBy p q i y))
    (ok : ∀ a ∈ edges p q, P a.1 a.2) : ∀ x y, Adj x y → P x y := by
  intro x y e
  obtain ⟨a,ma,i,eq⟩ := edges_rep hp hq e
  have := inv _ _ i (edges_adj ma) (ok a ma)
  simp only [pull,Prod.mk.injEq] at eq
  rwa [eq.1,eq.2] at this

theorem inc_move (af : Affine p q v F) (x y i : Site) :
    F (moveBy p q i y) - F (moveBy p q i x) = F y - F x := by rw [af,af]; omega

theorem fits_edges (hp : 0 < p) (hq : 0 < q) (pl : TPeriodic p q l) (af : Affine p q v F)
    (fit : ∀ a ∈ edges p q, k*l a.1 a.2 ≤ F a.2-F a.1) : Fits l k F :=
  edges_all hp hq (fun x y => k*l x y ≤ F y - F x)
    (fun x y i e h => by rw [pl x y i e,inc_move af]; exact h) fit

theorem tight_move (pl : TPeriodic p q l) (af : Affine p q v F)
    (i : Site) (e : Adj x y) :
    Tight l k F (moveBy p q i x) (moveBy p q i y) ↔ Tight l k F x y := by
  have ea : Adj (moveBy p q i x) (moveBy p q i y) := adj_shift e (lattice p q i)
  simp only [Tight,ea,e,pl x y i e,inc_move af,true_and]

theorem fraction_trans {a b c d f g : Int} (hb : 0 < b) (hd : 0 < d) (hg : 0 < g)
    (u : a*d ≤ c*b) (v : c*g ≤ f*d) : a*g ≤ f*b := by
  have u' := Int.mul_le_mul_of_nonneg_right u (Int.le_of_lt hg)
  have v' := Int.mul_le_mul_of_nonneg_right v (Int.le_of_lt hb)
  have h : (a*g)*d ≤ (f*b)*d := by
    calc
      _ = a*d*g := by grind
      _ ≤ c*b*g := u'
      _ = c*g*b := by grind
      _ ≤ f*d*b := v'
      _ = _ := by grind
  exact Int.le_of_mul_le_mul_right h hd

theorem fraction_min {α : Type} (P : α → Prop) (n k : α → Int) (xs : List α)
    (pos : ∀ x ∈ xs, P x → 0 < k x) (some : ∃ x ∈ xs, P x) :
    ∃ x ∈ xs, P x ∧ ∀ y ∈ xs, P y → n x*k y ≤ n y*k x := by
  classical
  induction xs with
  | nil => simp at some
  | cons a xs ih =>
    by_cases h : ∃ x ∈ xs, P x
    · obtain ⟨x,mx,hx,low⟩ := ih (fun y my => pos y (by simp [my])) h
      by_cases good : P a ∧ n a*k x ≤ n x*k a
      · refine ⟨a,by simp,good.1,?_⟩
        intro y my hy
        rcases List.mem_cons.mp my with rfl | m
        · exact Int.le_refl _
        · exact fraction_trans (pos a (by simp) good.1) (pos x (by simp [mx]) hx)
            (pos y my hy) good.2 (low y m hy)
      · refine ⟨x,by simp [mx],hx,?_⟩
        intro y my hy
        rcases List.mem_cons.mp my with rfl | m
        · exact Int.le_of_not_gt (fun e => good ⟨hy,Int.le_of_lt e⟩)
        · exact low y m hy
    · obtain ⟨x,mx,hx⟩ := some
      have ex : x = a := (List.mem_cons.mp mx).resolve_right (fun m => h ⟨x,m,hx⟩)
      subst x
      refine ⟨a,by simp,hx,fun y my hy => ?_⟩
      have ey := (List.mem_cons.mp my).resolve_right (fun m => h ⟨y,m,hy⟩)
      rw [ey]; exact Int.le_refl _

theorem Affine.decrease (af : Affine p q v F) (hv : v ≠ O) :
    ∃ x y, Adj x y ∧ F y < F x := by
  apply Classical.byContradiction; intro bad
  have eq (x y : Site) (e : Adj x y) : F y = F x := by
    have := Int.le_of_not_gt (fun a => bad ⟨x,y,e,a⟩)
    have := Int.le_of_not_gt (fun a => bad ⟨y,x,e.symm,a⟩)
    omega
  have con (x : Site) : F x = F O :=
    site_induction (fun z => F z = F O) (a:=O) rfl
      (fun z h => ⟨(eq z _ (.inl rfl)).trans h,(eq z _ (.inr (.inl rfl))).trans h,
        (eq z _ (.inr (.inr (.inl rfl)))).trans h,
        (eq z _ (.inr (.inr (.inr rfl)))).trans h⟩) x
  have h := con (lattice p q v)
  rw [af.at_lattice] at h
  have := norm_pos hv
  omega

end Arena.Slope
