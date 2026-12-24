import Arena.AltColumns

/-! A bounded-slope refinement of the shadow alternative. In every
realised band the bound is the same as for the original fields. -/
namespace Arena.Alt.Face
open Arena.Slope

variable (f : Face)

def BandAt (b : Field) (D r : Nat) (g : Signed) : Prop :=
  ∃ h, Physical b h ∧ Cyl f.T h ∧ SlopeBound h D ∧
    ∀ x, (f.Y x).natAbs ≤ r → h x = g x

def BandD (b : Field) (D : Nat) (g : Signed) : Prop := ∀ r : Nat, f.BandAt b D r g

def ShadowD {b : Field} {D : Nat} (c : f.Rates b D) (v : Site) (F : Signed) (k : Int) : Prop :=
  f.m = 0 ∧ k = c.den ∧ (dot v f.s = c.left ∨ dot v f.s = c.right) ∧
    ∃ G, Affine f.p f.q v G ∧ (∀ x, G x ≤ F x) ∧ (∃ x, G x = F x) ∧
      f.BandD b D (fun x => ceil k (G x)) ∧
      f.Perturb b F k (fun x => G x < F x) (-1)

def ViolationD {b : Field} {D : Nat} (c : f.Rates b D) : Prop :=
  ∃ (v : Site) (F : Signed) (k : Int),
    0 < k ∧ Affine f.p f.q v F ∧ dot v f.t = k*f.m ∧
    k*f.lo < dot v f.s ∧ dot v f.s < k*f.hi ∧
    f.Perturb b F k (fun _ => True) 1 ∧
    (f.Special c v k ∨ f.Perturb b F k (fun _ => True) (-1) ∨ f.ShadowD c v F k)

variable {f} {b : Field} {D r s : Nat} {g : Signed} {c : f.Rates b D}

theorem BandAt.shrink (h : f.BandAt b D r g) (le : s ≤ r) : f.BandAt b D s g := by
  obtain ⟨u,hu,cu,du,eq⟩ := h
  exact ⟨u,hu,cu,du,fun x hx => eq x (Nat.le_trans hx le)⟩

theorem BandD.forget (h : f.BandD b D g) : f.BandLocal b g := by
  intro r
  obtain ⟨u,hu,cu,_,eq⟩ := h r
  exact ⟨u,hu,cu,eq⟩

theorem ViolationD.forget (h : f.ViolationD c) : f.Violation c := by
  obtain ⟨v,F,k,hk,af,ht,lo,hi,p,t⟩ := h
  refine ⟨v,F,k,hk,af,ht,lo,hi,p,?_⟩
  rcases t with a|a|⟨hm,e,ep,G,ag,l,hit,band,neg⟩
  · exact Or.inl a
  · exact Or.inr (Or.inl a)
  exact Or.inr (Or.inr ⟨hm,e,ep,G,ag,l,hit,band.forget,neg⟩)

theorem Y_zero (g : Face) : g.Y O = 0 := by
  have h := g.Y_pt O 0 0
  rwa [point_zero,times_zero] at h

theorem band_of_points (cg : Cyl f.T g)
    (points : ∀ x, (f.Y x).natAbs ≤ r →
      ∃ u, Physical b u ∧ Cyl f.T u ∧ SlopeBound u D ∧ u x = g x ∧
        ∀ z, (f.Y z).natAbs ≤ r → u z ≤ g z) :
    f.BandAt b D r g := by
  have join (l : List Site) :
      ∃ u, Physical b u ∧ Cyl f.T u ∧ SlopeBound u D ∧
        (∀ z, (f.Y z).natAbs ≤ r → u z ≤ g z) ∧
        ∀ z ∈ l, (f.Y z).natAbs ≤ r → u z = g z := by
    induction l with
    | nil =>
      obtain ⟨u,h,c,s,_,le⟩ := points O (by simp [Y_zero])
      exact ⟨u,h,c,s,le,fun _ e => by simp at e⟩
    | cons x l ih =>
      obtain ⟨u,hu,cu,su,le,hit⟩ := ih
      by_cases small : (f.Y x).natAbs ≤ r
      · obtain ⟨v,hv,cv,sv,eq,bnd⟩ := points x small
        refine ⟨_,hu.join hv,?_,?_,?_,?_⟩
        · intro z; dsimp only; rw [cu,cv]
        · intro z y e; have := su z y e; have := sv z y e; dsimp only; omega
        · intro z hz; have := le z hz; have := bnd z hz; omega
        · intro z mem hz
          have := le z hz
          have := bnd z hz
          rcases List.mem_cons.mp mem with rfl|e
          · omega
          have := hit z e hz
          omega
      refine ⟨u,hu,cu,su,le,?_⟩
      intro z mem hz
      rcases List.mem_cons.mp mem with rfl|e
      · exact False.elim (small hz)
      exact hit z e hz
  obtain ⟨u,h,c,s,_,eq⟩ := join (fortSquare (f.reach 0 r))
  refine ⟨u,h,c,s,?_⟩
  intro x hx
  rw [f.cyl_decomp c x,f.cyl_decomp cg x]
  apply eq
  · have := f.pt_radius (w:=0) x (z:=0) (by decide) hx
    apply (mem_fortSquare ..).mpr
    unfold radius at this
    omega
  · rwa [Y_pt]

end Arena.Alt.Face
