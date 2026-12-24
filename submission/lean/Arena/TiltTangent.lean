import Arena.TiltPeak

/-! Small rational perturbations. At a first contact, every tight
edge leads to a contact at an equal or earlier position. For a last
contact the orientation is reversed. -/
namespace Arena.Slope

def Tight (l : Template) (k : Int) (F : Signed) (x y : Site) :=
  Adj x y ∧ k*l x y = F y - F x

def Safe (p q : Nat) (t s : Site) (G : Signed) (n k : Int) (F : Signed) :=
  ∀ x j, Contact p q t s G n k F x j → ∀ y, Adj x y → 0 ≤ level p q t y + j

def sampled (p q : Nat) (s : Site) (G J : Signed) : Template :=
  fun x y => G (scroll p q s y (J x)) - G (scroll p q s x (J x))

def Room (b : Field) (p q : Nat) (t : Site) (F : Signed) (n k e : Int) : Prop :=
  ∃ (l : Template) (a c : Int), TPeriodic p q l ∧ Valid b l ∧ Fits l k F ∧
    0 < c ∧ 0 ≤ a ∧ 0 < e*(a*k-n*c) ∧ Member p q l (times a (normal t)) c

variable {b : Field} {G F J H : Signed} {p q : Nat} {t s x y u v : Site} {n k e : Int}
  {l : Template}

theorem Fits.perturb (fl : Fits l k F) (hp : 0 < p) (hq : 0 < q)
    (ah : Affine p q u H) (tight : ∀ x y, Tight l k F x y → H x ≤ H y) :
    ∃ B : Int, 0 < B ∧ ∀ M : Int, B ≤ M → Fits l (M*k) (fun x => M*F x + H x) := by
  obtain ⟨B,hB⟩ := ah.slope_bound hp hq
  refine ⟨B+1,by omega,?_⟩
  intro M hM x y adj
  have fit := fl x y adj
  have h := hB y x adj.symm
  dsimp only
  rw [Int.mul_assoc]
  by_cases a : k*l x y = F y-F x
  · have := tight x y ⟨adj,a⟩
    rw [a,Int.mul_sub]; omega
  · have h1 := Int.mul_le_mul_of_nonneg_left (show k*l x y + 1 ≤ F y - F x by omega)
      (show 0 ≤ M by omega)
    rw [Int.mul_add,Int.mul_one,Int.mul_sub] at h1
    omega

theorem Fits.tangent (fl : Fits l k F) (hp : 0 < p) (hq : 0 < q)
    (af : Affine p q v F) (ah : Affine p q u H)
    (tight : ∀ x y, Tight l k F x y → H x ≤ H y) :
    ∃ B : Int, 0 < B ∧ ∀ M : Int, B ≤ M → Member p q l (shift (times M v) u) (M*k) := by
  obtain ⟨B,hB,fit⟩ := fl.perturb hp hq ah tight
  exact ⟨B,hB,fun M hM => ⟨_,(af.scale M).add ah,fit M hM⟩⟩

theorem sampled_valid (per : Axial b p q) (gg : Good b G) (s : Site) (J : Signed) :
    Valid b (sampled p q s G J) := by
  intro x
  let i := times (J x) s
  have h := gg (moveBy p q i x)
  obtain ⟨a,c,d,e⟩ := move_succ p q i x
  have r : b (moveBy p q i x) = b x := per _ _ _
  rw [At,r,a,c,d,e] at h
  simp only [ValidAt,sampled,scroll]; dsimp only [i] at h; omega

theorem Extreme.periodic (ex : Extreme p q t s G n k F e J) (pk : Peak p q t s G n k F)
    (fr : Frame p q t s) (cg : Cyl (lattice p q t) G) (he : e = 1 ∨ e = -1) :
    TPeriodic p q (sampled p q s G J) := by
  intro x y i _
  have ej : J (moveBy p q i x) + determinant t i = J x := by
    rw [ex.affine pk fr cg he,dot_left,normal_dot]; omega
  unfold sampled
  rw [fr.cyl_scroll cg,fr.cyl_scroll cg,ej]

theorem Extreme.fits (ex : Extreme p q t s G n k F e J) (pk : Peak p q t s G n k F)
    (safe : Safe p q t s G n k F) : Fits (sampled p q s G J) k F := by
  intro x y adj
  have a := (ex.hit x).2
  have c := pk.upper y (J x) (safe x (J x) (ex.hit x) y adj)
  unfold score at a c
  rw [sampled,Int.mul_sub]; omega

theorem Extreme.active (ex : Extreme p q t s G n k F e J)
    (safe : Safe p q t s G n k F) (x y : Site) (h : Tight (sampled p q s G J) k F x y) :
    -e * J x ≤ -e * J y := by
  obtain ⟨adj,eq⟩ := h
  have a := (ex.hit x).2
  have v : Contact p q t s G n k F y (J x) := by
    refine ⟨safe x (J x) (ex.hit x) y adj,?_⟩
    rw [sampled,Int.mul_sub] at eq
    unfold score at a ⊢; omega
  have := ex.first y (J x) v
  rw [Int.neg_mul,Int.neg_mul]; omega

theorem Extreme.room (ex : Extreme p q t s G n k F e J) (pk : Peak p q t s G n k F)
    (safe : Safe p q t s G n k F) (fr : Frame p q t s) (per : Axial b p q)
    (cg : Cyl (lattice p q t) G) (gg : Good b G) (hk : 0 < k) (hn : 0 ≤ n)
    (he : e = 1 ∨ (e = -1 ∧ 0 < n)) : Room b p q t F n k e := by
  have su : e = 1 ∨ e = -1 := by omega
  have fit := ex.fits pk safe
  obtain ⟨B,hB,spec⟩ := fit.tangent fr.hp fr.hq (pk.affine fr cg)
    ((ex.affine pk fr cg su).scale (-e)) (ex.active safe)
  have mem := spec B (Int.le_refl _)
  have eq : shift (times B (times n (normal t))) (times (-e) (times (-1) (normal t))) =
      times (B*n+e) (normal t) := by
    simp only [shift,times]; grind
  rw [eq] at mem
  refine ⟨_,_,_,ex.periodic pk fr cg su,sampled_valid per gg s J,fit,Int.mul_pos hB hk,?_,?_,mem⟩
  · rcases he with rfl | ⟨rfl,hn⟩
    · have := Int.mul_nonneg (Int.le_of_lt hB) hn; omega
    · have := Int.mul_pos hB hn; omega
  · have h : (B*n+e)*k-n*(B*k) = e*k := by grind
    rw [h]; rcases su with rfl|rfl <;> omega

end Arena.Slope
