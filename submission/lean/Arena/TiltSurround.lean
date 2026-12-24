import Arena.TiltRadius

/-! If the feasible companions of an attainable profile surround its
slope together with the linked increments, then all these companions
are themselves attainable. Finite lists are used only in the proof. -/
namespace Arena.Slope

def Mate (b : Field) (p q : Nat) (f : Signed) (w : Site) : Prop :=
  ∃ l, TPeriodic p q l ∧ Valid b l ∧ Fits l 1 f ∧ IntegerCell p q l w

def Options (b : Field) (p q : Nat) (f : Signed) (w : Site) : Prop :=
  Linked b p q w ∨ Mate b p q f w

def NormalAt (b : Field) (p q : Nat) (f : Signed) (v i : Site) : Prop :=
  ∀ w, Options b p q f w → dot w i ≤ dot v i

variable {b : Field} {p q D r : Nat} {s t x y v w a z i e : Site}
  {F H d f g : Signed} {l : Template} {k c A B : Int}

theorem finite_box_list (P : Site → Prop) (r : Nat) (bd : ∀ w, P w → radius w ≤ r) :
    ∃ V : List Site, ∀ w, w ∈ V ↔ P w := by
  classical
  refine ⟨(fortSquare r).filter (fun w => decide (P w)),fun w => ?_⟩
  simp only [List.mem_filter,decide_eq_true_eq,and_iff_right_iff_imp]
  intro hw
  apply (mem_fortSquare ..).mpr
  have := bd w hw; unfold radius at this; omega

theorem Options.bound (u : Setting b p q D d) (af : Affine p q v f) (h : Options b p q f w) :
    radius w ≤ budgetRadius p q + radius v + 2*span p q := by
  rcases h with a|⟨l,_,vl,lf,mw⟩
  · have := a.radius_bound u; omega
  · obtain ⟨x,y⟩ := IntegerCell.dist (v:=v) ⟨f,af,lf⟩ mw u.hp u.hq vl
    simp only [vec] at x y; unfold radius; omega

theorem Options.list (u : Setting b p q D d) (af : Affine p q v f) :
    ∃ V : List Site, ∀ w, w ∈ V ↔ Options b p q f w :=
  finite_box_list _ _ (fun _ hw => Options.bound u af hw)

theorem signed_above (f g : Signed) (r : Nat) : ∃ A : Int, ∀ x, radius x ≤ r → g x ≤ f x + A := by
  obtain ⟨B,hB⟩ := finite_signed_bound (fun x => g x - f x) r
  exact ⟨B,fun x hx => by have := hB x (by unfold Box; unfold radius at hx; omega); omega⟩

theorem signed_below (f g : Signed) (r : Nat) : ∃ A : Int, ∀ x, radius x ≤ r → f x+A ≤ g x := by
  obtain ⟨B,hB⟩ := signed_above g f r
  exact ⟨-B,fun x hx => by have := hB x hx; omega⟩

/-- Each companion is put beneath the target on the requested square,
and capped by the given attainable affine phase elsewhere. -/
theorem blend (u : Setting b p q D d) (r : Nat) (A B : Int)
    (low : ∀ x, radius x ≤ r → d x + B ≤ g x)
    (high : ∀ x, radius x ≤ r → g x ≤ f x + A)
    (lg : Fits l 1 g) (lf : Fits l 1 f) (vl : Valid b l)
    (V : List Site) (inv : ∀ w ∈ V, Options b p q f w) :
    ∃ h C, Good b h ∧ (∀ x, radius x ≤ r → h x = g x) ∧
      (∀ x, d x+B ≤ h x ∧ h x ≤ max (d x+B) (f x+A)) ∧
      ∀ x, h x < f x+A → ∀ w ∈ V, dot w (cell p q x) ≤ h x + C := by
  induction V with
  | nil =>
    let h := fun x => max (d x+B) (min (g x) (f x+A))
    refine ⟨h,0,(u.cap.local.good.plus B).join ((lg.min (lf.plus A)).good vl),?_,?_,?_⟩
    · intro x hx; dsimp [h]; have := low x hx; have := high x hx; omega
    · intro x; dsimp [h]; omega
    · simp
  | cons w V ih =>
    obtain ⟨h,C,gh,eh,bd,old⟩ := ih (fun z hz => inv z (by simp [hz]))
    rcases inv w (by simp) with lw|⟨m,_,vm,mf,G,aG,mG⟩
    · let K := (D*(p+q):Nat)
      refine ⟨h,max C ((K:Int)-B),gh,eh,bd,?_⟩
      intro x hx z mz
      rcases List.mem_cons.mp mz with rfl|mz
      · have := lw.under u (cell p q x)
        have hh : d (lattice p q (cell p q x)) ≤ d x + K := u.drift x
        have := (bd x).1
        omega
      · have := old x hx z mz; omega
    · obtain ⟨T,ht⟩ := signed_below G g r
      let g' := fun x => min (f x+A) (G x+T)
      let H := fun x => max (h x) (g' x)
      obtain ⟨L,hL⟩ := aG.near u.hp u.hq
      refine ⟨H,max C ((L:Int)-T),gh.join (((mf.plus A).min (mG.plus T)).good vm),?_,?_,?_⟩
      · intro x hx; have := ht x hx; have := eh x hx; dsimp [H,g']; omega
      · intro x; have := bd x; dsimp [H,g']; omega
      · intro x hx z mz
        dsimp only [H,g'] at hx ⊢
        rcases List.mem_cons.mp mz with rfl|mz
        · have e := hL x; dsimp only at e; omega
        · have := old x (by omega) z mz; omega

theorem surround_local (u : Setting b p q D d) (af : Affine p q v f) (loc : Local b f)
    (all : ∀ i, i ≠ O → ∃ w, Options b p q f w ∧ dot v i < dot w i)
    (lg : Fits l 1 g) (lf : Fits l 1 f) (vl : Valid b l) : Local b g := by
  obtain ⟨V,hV⟩ := Options.list u af
  apply local_closure
  intro r
  obtain ⟨A,ha⟩ := signed_above f g r
  obtain ⟨B,hb⟩ := signed_below d g r
  obtain ⟨h,C,gh,eh,bd,old⟩ := blend u r A B hb ha lg lf vl V (fun w => (hV w).mp)
  obtain ⟨T,hT⟩ := (af.near u.hp u.hq).plus A
  let R := radius v+(budgetRadius p q+radius v+2*span p q)
  let M := (C+T).natAbs
  let P := fun a => ∃ w, Options b p q f w ∧ a = vec v w
  have bnd (a : Site) (ha : P a) : radius a ≤ R := by
    obtain ⟨w,hw,rfl⟩ := ha
    exact Nat.le_trans (vec_rad _ _) (Nat.add_le_add (Nat.le_refl _) (Options.bound u af hw))
  have str (i : Site) (ne : i ≠ O) : ∃ a, P a ∧ 0 < dot a i := by
    obtain ⟨w,mw,gt⟩ := all i ne
    exact ⟨_,⟨w,mw,rfl⟩,by rw [dot_symm (vec _ _),dot_vec,dot_symm i w,dot_symm i v]; omega⟩
  refine ⟨h,((u.cap.local.plus B).join (loc.plus A)).modify gh ?_,eh⟩
  refine ⟨p+q+(p+q)*gapSize R M,fun x hx => ?_⟩
  have := bd x
  by_cases e : h x < f x+A
  · exfalso
    apply Nat.not_le_of_gt (cell_growth u.hp u.hq x _ hx)
    apply gap_bound bnd str
    rintro a ⟨w,mw,rfl⟩
    have := old x e w ((hV w).mpr mw)
    have h1 := hT x; dsimp only at h1
    rw [dot_symm (vec _ _),dot_vec,dot_symm _ w,dot_symm _ v]
    dsimp [M]; omega
  · omega

theorem Linked.normal_exists (lv : Linked b p q v) (u : Setting b p q D d)
    (af : Affine p q v f) (loc : Local b f) (ne : t ≠ O)
    (sup : ∀ w, Linked b p q w → dot w t ≤ dot v t) :
    ∃ i, i ≠ O ∧ NormalAt b p q f v i := by
  apply Classical.byContradiction; intro bad
  have all (i : Site) (ni : i ≠ O) : ∃ w, Options b p q f w ∧ dot v i < dot w i := by
    apply Classical.byContradiction; intro z
    exact bad ⟨i,ni,fun w hw => Int.le_of_not_gt (fun h => z ⟨w,hw,h⟩)⟩
  obtain ⟨w,mw,gt⟩ := all t ne
  apply Int.not_le_of_gt gt
  apply sup w
  rcases mw with a|⟨l,pl,vl,lf,g,ag,lg⟩
  · exact a
  exact lv.anchor.push (by decide) pl vl ⟨f,af,lf⟩ ⟨g,ag,lg⟩
    ⟨g,ag,surround_local u af loc all lg lf vl⟩

end Arena.Slope
