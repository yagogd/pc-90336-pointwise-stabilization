import Arena.TiltTrace

/-!
For any integral linear coordinate on a cylinder, a one-sided uniform bound on
the gradients of bounded solutions gives a slope-one bound with additive error.
The proof also works for an oblique, nonprimitive cylinder.
-/
namespace Arena.Slope

variable {b : Field} {f g : Signed} {D : Nat} {t a x y : Site}

theorem Strip.osc (s : Strip b a t) (h : SlopeBound f D) (hc : Cyl t f)
    {r : Nat} (hr : (dot a y-dot a x).natAbs ≤ r) :
    f y ≤ f x + (D * widthCost a t r : Nat) := by
  obtain ⟨z,k,hz,e⟩ := s.cover (u:=r) (vec x y) (by rwa [dot_vec])
  have eq : y = shift (shift x z) (times k t) := by rw [shift_assoc,← e,plus_vec]
  rw [eq,hc.multiple]
  have := h.drift x z
  have := Nat.mul_le_mul_left D hz
  omega

/-- Only fields periodic in this one direction occur in this hypothesis. -/
def CylGradient (b : Field) (t : Site) (D : Nat) : Prop :=
  ∀ h, Held b h → Cyl t h → SlopeBound h D

theorem cyl_gradient (hd : GradientBound b D) (t : Site) : CylGradient b t D :=
  fun _ hf _ => hf.1.local.slope hd

def CylRise (b : Field) (a t : Site) (B : Nat) : Prop :=
  ∀ f, Physical b f → Cyl t f → ∀ x, 0 ≤ dot a x → f x ≤ f O + dot a x + B

theorem cylinder_slope_one (hb : Stable b) (s : Strip b a t) (hd : CylGradient b t D) :
    ∃ B, CylRise b a t B := by
  obtain ⟨z,hz⟩ := exists_positive s.ne
  let P : Signed → Prop := fun h => Held b h ∧ Cyl t h
  have bd (h : Signed) (hh : P h) : h z ≤ (D * radius z : Nat) := by
    have := (hd _ hh.1 hh.2).origin z
    have := hh.1.2; omega
  obtain ⟨u,hu,top⟩ := intMax P (fun g => g z) _ ⟨Held.zero hb,fun _ => rfl⟩ _ bd
  obtain ⟨A,hA⟩ := hu.1.1.2
  let r := max (radius a) (dot a z).natAbs
  let L := D * widthCost a t r
  let B := L + A.natAbs + r
  refine ⟨B,fun g hg cg x hx => ?_⟩
  let w : Signed := fun x => g x - g O
  have hw : Held b w := hg.hold
  have cw : Cyl t w := cg.hold
  have sw := hd _ hw cw
  apply Int.le_of_not_gt
  intro bad
  have high : dot a x + B < w x := by unfold w; omega
  have xz : dot a z < dot a x := by
    apply Int.lt_of_not_ge
    intro le
    have small : (dot a x-dot a O).natAbs ≤ r := by rw [dot_zero]; unfold r; omega
    have h : w x ≤ w O + (L:Int) := s.osc sw cw small
    have := hw.2
    unfold B at high; omega
  let U := fun y => dot a y < dot a x
  let v : Signed := fun y => if dot a y < dot a x then max (w y) (u y + dot a y) else w y
  have wall (i j : Site) (hi : U i) (e : Adj i j) (hj : ¬ U j) : u j + dot a j ≤ w j := by
    have ha := dot_adj a e
    unfold U at hi hj
    have near : (dot a x-dot a j).natAbs ≤ r := by unfold r; omega
    have h : w x ≤ w j + (L:Int) := s.osc sw cw near
    have := hA j
    have : radius a ≤ r := Nat.le_max_left ..
    unfold B at high
    omega
  have hv : Good b v := hw.1.1.splice (hu.1.1.1.tilt a) wall
  obtain ⟨W,hW⟩ := hw.1.2
  have pv : Physical b v := by
    refine ⟨hv,max W (A + dot a x),fun y => ?_⟩
    have := hW y; have := hA y
    unfold v; split <;> omega
  have cv : Cyl t v := by
    intro y
    simp only [v,dot_shift,s.transverse,Int.add_zero,hu.2 y,cw y]
  have zv : v O = 0 := by
    simp [v,hw.2,hu.1.2,show 0 < dot a x by omega]
  have comp : v z ≤ u z := top v ⟨⟨pv,zv⟩,cv⟩
  simp only [v,xz,↓reduceIte] at comp
  omega

end Arena.Slope
