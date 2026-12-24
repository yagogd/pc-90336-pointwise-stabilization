import Arena.PointGuardSplice

/-!
A wall need not go all the way to the left-hand cut. A second possible
end is unbounded height in a fixed strip. Either separates from the box.
-/
namespace Arena.Pinned

open Arena.Slope Arena.Point

def BoxReach (P : Site → Prop) (X Y : Site) (M : Int) (x : Site) : Prop :=
  ∃ w, projection X w ≤ M ∧ projection Y w ≤ M ∧ Reach P w x

def Wall (P : Site → Prop) (X Y : Site) (i j M : Int) : Prop :=
  ∃ z, ArmTo P Y X z j (M+radius X) ∧
    (ArmTo P X Y z i (M+radius Y+1) ∨
      (Capped (fun x => P x ∧ M+radius Y+1 ≤ projection Y x ∧ i < projection X x) X ∧
       ∀ L : Int, ∃ t,
         Reach (fun x => P x ∧ M+radius Y+1 ≤ projection Y x ∧ i < projection X x) z t ∧
         L ≤ projection Y t))

variable {H h f : Signed} {P Q : Site → Prop} {X Y z : Site} {i j M A m : Int}

theorem BoxReach.step (r : BoxReach P X Y M z) {w} (e : Adj z w) (a : P w) :
    BoxReach P X Y M w := by
  obtain ⟨x,l,d,q⟩ := r
  exact ⟨x,l,d,q.step e a⟩

theorem BoxReach.mono (r : BoxReach P X Y M z) (sub : ∀ x, P x → Q x) :
    BoxReach Q X Y M z := by
  obtain ⟨x,l,d,q⟩ := r
  exact ⟨x,l,d,q.mono sub⟩

theorem BoxReach.here (p : P z) (x : projection X z ≤ M) (y : projection Y z ≤ M) :
    BoxReach P X Y M z := ⟨z,x,y,.base p⟩

theorem Wall.capped (bar : Wall P X Y i j M) (det : determinant X Y ≠ 0)
    (sep : ∀ w, Q w → ¬P w) (inside : ∀ w, Q w → i < projection X w ∧ j < projection Y w) :
    Capped (BoxReach Q X Y M) X := by
  obtain ⟨z,⟨s,a,low⟩,left|⟨⟨B,hB⟩,climb⟩⟩ := bar
  · obtain ⟨t,c,l⟩ := left
    have arc : Arc P X Y i j M := by
      refine ⟨t,s,Reach.trans (y:=z) (c.symm.mono ?_) (a.mono ?_),l,low⟩
      · exact fun _ h => ⟨h.1,.inr (by have := h.2; omega)⟩
      · exact fun _ h => ⟨h.1,.inl h.2⟩
    obtain ⟨R,hR⟩ := arc.bound det sep inside
    refine ⟨radius X*R,?_⟩
    rintro x ⟨w,wx,wy,path⟩
    exact Int.le_of_not_gt (fun e => Nat.not_le_of_lt (far_site X R x (by omega))
      (hR w x wx wy path))
  · obtain ⟨K,hK⟩ := Planar.finite_path a X Y
    refine ⟨max K B,?_⟩
    rintro x ⟨w,wx,wy,path⟩
    apply Int.le_of_not_gt; intro large
    obtain ⟨L,hL⟩ := Planar.finite_path path Y X
    obtain ⟨t,c,l⟩ := climb L
    let V (u) := P u ∧ projection X u ≤ max K B ∧
      (M+radius Y ≤ projection Y u ∨ M < projection X u)
    have through : Reach V s t := by
      apply Reach.trans (y:=z)
      · apply hK.symm.mono
        intro u hu
        have := hu.1.2
        have := hu.2.1
        exact ⟨hu.1.1,by omega,.inr (by
          have : 0 < radius X := by
            apply Nat.lt_of_not_ge
            intro eq
            unfold radius at eq
            exact det_nz det (Prod.ext (by unfold O; omega) (by unfold O; omega))
          omega)⟩
      · apply c.mono
        intro u hu
        have := hu.2.1
        exact ⟨hu.1,Int.le_trans (hB _ hu) (Int.le_max_right ..),.inl (by omega)⟩
    obtain ⟨u,hv,off⟩ := Planar.barrier (det_swap det) through hL
      (fun _ h => by have := h.2.2; omega)
      (.inr (fun _ h => Int.lt_of_le_of_lt h.2.1 large))
      (fun _ h => Int.lt_of_le_of_lt low (inside _ h.1).2)
      (.inr (fun _ h => Int.le_trans h.2.1 l))
    exact sep _ off.1 hv.1

def Added (H h f : Signed) (m : Int) (X Y : Site) (M : Int) (x : Site) : Prop :=
  max (H x) (h x) ≤ f x + m ∧
    ¬BoxReach (fun w => max (H w) (h w) ≤ f w + m) X Y M x

structure Raised (H h f : Signed) (m : Int) (X Y : Site) (i j M : Int)
    (U : Site → Prop) : Prop where
  inside : ∀ x, U x → i < projection X x ∧ j < projection Y x
  away : ∀ x, U x → M < projection X x ∨ M < projection Y x
  exact : ∀ x, U x → H x = f x + m ∧ h x ≤ H x
  edge : ∀ x, U x → ∀ y, Adj x y → ¬U y → f y + (m+1) ≤ max (H y) (h y)
  cap : Capped (fun x => max (H x) (h x) ≤ f x + m ∧ ¬U x) X

theorem Wall.raised (bar : Wall (Crest (fun x => max (H x) (h x)) f (m+1)) X Y i j M)
    (det : determinant X Y ≠ 0) (inside : Inside H f (m+1) X Y i j)
    (drain : ∀ x, H x < f x + m → BoxReach (fun w => H w < f w + m) X Y M x)
    (le : ∀ x, h x ≤ H x + 1) :
    Raised H h f m X Y i j M (Added H h f m X Y M) := by
  let Q (x) := max (H x) (h x) ≤ f x + m
  have within (x) (hx : Q x) := inside x (by unfold Q at hx; omega)
  refine ⟨fun x hx => within _ hx.1,?_,?_,?_,?_⟩
  · intro x hx
    by_cases large : M < projection X x
    · exact .inl large
    · exact .inr (Int.lt_of_not_ge (fun e => hx.2 (.here hx.1 (by omega) e)))
  · intro x hx
    have low : ¬ H x < f x + m := fun e => hx.2 ((drain x e).mono
      (fun w hw => by have := le w; omega))
    have := hx.1
    omega
  · intro x hx y e out
    apply Int.le_of_not_gt
    intro lt
    exact out ⟨by omega,fun r => hx.2 (r.step e.symm hx.1)⟩
  · apply (bar.capped det (Q:=Q) (fun _ h => by unfold Q at h; simp only [Crest]; omega)
      within).mono
    exact fun _ h => Classical.byContradiction (fun e => h.2 ⟨h.1,e⟩)

#print axioms Wall.raised

end Arena.Pinned
