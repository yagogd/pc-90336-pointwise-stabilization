import Arena.AltCylinder

/-! Cutting out a repeated neighbourhood on a physical cylinder. Every
edge touching the cut has the same difference in one of the two sources. -/
namespace Arena.Alt.Face
open Arena.Slope

variable (f : Face)

structure Patch (b : Field) (D H : Nat) (g h : Signed) : Prop where
  phys : Physical b h
  cyl : Cyl f.T h
  slope : SlopeBound h D
  same : ∀ x, (f.Y x).natAbs ≤ H → h x = g x

def Seam (h : Signed) (i j c : Int) : Prop :=
  ∀ x, (f.Y x).natAbs ≤ f.width → h (f.tr x j) = h (f.tr x i) + c

def cut (h : Signed) (i j c : Int) (x : Site) :=
  if f.Y x < i then h x else h (f.tr x (j-i)) - c

variable {f} {h g : Signed} {b : Field} {i j c a n d : Int} {D H : Nat}

theorem BandD.patch (hg : f.BandD b D g) (H : Nat) : ∃ h, f.Patch b D H g h := by
  obtain ⟨h,hp,hc,sl,eq⟩ := hg H
  exact ⟨h,hp,hc,sl,eq⟩

namespace Seam

theorem jump (e : f.Seam h i j c) {x : Site} (hx : (f.Y x-i).natAbs ≤ f.width) :
    h (f.tr x (j-i)) = h x + c := by
  have := e (f.tr x (-i)) (by rw [Y_tr]; omega)
  rwa [tr_tr,tr_tr,show -i+i=0 by omega,show -i+j=j-i by omega,tr_zero] at this

theorem back (e : f.Seam h i j c) {x : Site} (hx : (f.Y x-j).natAbs ≤ f.width) :
    h x = h (f.tr x (i-j)) + c := by
  have := e (f.tr x (-j)) (by rw [Y_tr]; omega)
  rwa [tr_tr,tr_tr,show -j+j=0 by omega,show -j+i=i-j by omega,tr_zero] at this

theorem left (e : f.Seam h i j c) {x : Site} (hx : f.Y x ≤ i + f.width) :
    f.cut h i j c x = h x := by
  rw [cut]
  split
  · rfl
  · rw [e.jump (by omega)]; omega

theorem right (e : f.Seam h i j c) {x : Site} (hx : i - f.width ≤ f.Y x) :
    f.cut h i j c x = h (f.tr x (j-i)) - c := by
  rw [cut]
  split
  · rw [e.jump (by omega)]; omega
  · rfl

theorem preserve (e : f.Seam h i j c) (per : Axial b f.p f.q)
    (u : f.Patch b D H g h) (le : H ≤ i) : f.Patch b D H g (f.cut h i j c) := by
  refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
  · intro x
    by_cases small : f.Y x < i
    · refine (u.phys.1 x).lift (e.left (by omega)) ?_
      intro y hy
      have := f.Y_adj hy
      rw [e.left (by omega)]
      exact Int.le_refl _
    apply transport (c:= -c) (f.tr_per per (j-i)) (u.phys.1 _)
    · exact (e.right (by omega)).trans (Int.sub_eq_add_neg ..)
    · intro y hy
      have := f.Y_adj hy
      exact (e.right (by omega)).trans (Int.sub_eq_add_neg ..)
  · obtain ⟨K,hK⟩ := u.phys.2
    refine ⟨max K (K-c),fun x => ?_⟩
    have := hK x
    have := hK (f.tr x (j-i))
    unfold cut; split <;> omega
  · intro x
    unfold cut
    rw [Y_cyl,u.cyl,tr_shift,u.cyl]
  · intro x y he
    have := f.Y_adj he
    by_cases small : f.Y x < i
    · rw [e.left (by omega),e.left (by omega)]
      exact u.slope x y he
    rw [e.right (by omega),e.right (by omega)]
    have := u.slope _ _ (f.tr_adj he (j-i))
    omega
  intro x hx
  exact (e.left (by omega)).trans (u.same x hx)

theorem before (e : f.Seam h i j c) (endpoint : f.Seam h a n d)
    (hle : j ≤ a) (lt : a < n) :
    f.Seam (f.cut h i j c) (a-(j-i)) (n-(j-i)) d := by
  intro x hx
  rw [e.right (by rw [Y_tr]; omega),e.right (by rw [Y_tr]; omega),tr_tr,tr_tr,
    show n-(j-i)+(j-i)=n by omega,show a-(j-i)+(j-i)=a by omega,endpoint x hx]
  omega

theorem inside (e : f.Seam h i j c) (endpoint : f.Seam h a n d)
    (hle : a ≤ i) (lt : j ≤ n) :
    f.Seam (f.cut h i j c) a (n-(j-i)) (d-c) := by
  intro x hx
  rw [e.right (by rw [Y_tr]; omega),e.left (by rw [Y_tr]; omega),tr_tr,
    show n-(j-i)+(j-i)=n by omega,endpoint x hx]
  omega

end Seam
end Arena.Alt.Face
