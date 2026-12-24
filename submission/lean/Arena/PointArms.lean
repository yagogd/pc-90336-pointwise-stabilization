import Arena.PointEscape
import Arena.PointPlanar

/-!
Two contact arms and an alternative for a half-plane.
The only escape controls used in the quadrant are stated in Axis.
Positive paths can be finite, depend on the target, and start at different
seeds. The arc or the stopping height is fixed before requesting such paths.
-/
namespace Arena.Point

variable {b : Field} {P : Site → Prop} {p q : Nat} {X Y z : Site}
variable {r d M : Int} {dx dy : Bool}

/-- For the axis of increasing X, the double test needs a cap on X only
above a transverse threshold. The simple test uses instead a transverse
cap and excludes a full front in the transverse direction. -/
def Axis (b : Field) (P : Site → Prop) (X Y : Site) (dual : Bool) (cut : Int) : Prop :=
  (dual = true → Capped (fun x => P x ∧ cut ≤ projection Y x) X) ∧
  (dual = false → Capped P Y ∧ ¬ FullFront b Y)

def InnerQuota (b : Field) (P : Site → Prop) (X Y : Site) (r : Int) : Prop :=
  ∀ x, P x → r + radius X ≤ projection X x → r + radius Y ≤ projection Y x →
    Quota b P x

theorem InnerQuota.symm (h : InnerQuota b P X Y r) : InnerQuota b P Y X r :=
  fun x hx a d => h x hx d a

def Arm (P : Site → Prop) (Y z : Site) (p q : Nat) (x : Site) : Prop :=
  P x ∧ projection Y z - armBudget p q Y ≤ projection Y x

theorem arm_root (root : P z) (Y : Site) (p q : Nat) : Arm P Y z p q z := ⟨root,by omega⟩

private theorem component_quota (_root : P z) (p q : Nat) (Y : Site)
    (quota : ∀ x, Reach (Arm P Y z p q) z x →
       projection Y z - armBudget p q Y + radius Y ≤ projection Y x → Quota b P x)
    (x : Site) (a : Reach (Arm P Y z p q) z x)
    (high : projection Y z - armBudget p q Y + radius Y ≤ projection Y x) :
    Quota b (Reach (Arm P Y z p q) z) x := by
  apply (quota _ a high).mono
  intro y e hy
  exact a.step e ⟨hy,by have := projection_step Y e.symm; omega⟩

/-- A contact sufficiently above the lower cut connects to the left
boundary without losing more than armBudget of its height. -/
theorem contact_arm (hb : Stable b) (per : Axial b p q) (hp : 0 < p) (hq : 0 < q)
    (nz : X ≠ O) (block : ¬ ReverseOffer b p q X Y dx)
    (xa : Axis b P X Y dx (r+d)) (ya : Axis b P Y X dy (r+d))
    (local' : InnerQuota b P X Y r) (le : (radius X : Int) ≤ d)
    (root : P z) (deep : r + d + armBudget p q Y ≤ projection Y z) :
    ∃ t, Reach (Arm P Y z p q) z t ∧ projection X t ≤ r+d := by
  apply Classical.byContradiction
  intro none
  let C := Reach (Arm P Y z p q) z
  have far (x : Site) (cx : C x) : r+d < projection X x :=
    Int.lt_of_not_ge (fun e => none ⟨x,cx,e⟩)
  have cut (x : Site) (cx : C x) : P x ∧ r+d ≤ projection Y x := by
    obtain ⟨hx,high⟩ := cx.finish
    exact ⟨hx,by omega⟩
  have quota (x : Site) (cx : C x)
      (high : projection Y z - armBudget p q Y + radius Y ≤ projection Y x) : Quota b C x := by
    apply component_quota root p q Y _ x cx high
    intro w cw h
    have := far w cw
    exact local' w (cut w cw).1 (by omega) (by omega)
  have low : Floored C X := ⟨r+d,fun x cx => Int.le_of_lt (far x cx)⟩
  have cap : Capped C Y := by
    cases e : dy with
    | true => exact (ya.1 e).mono (fun x cx => ⟨(cut x cx).1,Int.le_of_lt (far x cx)⟩)
    | false =>
      obtain ⟨top,forbidden⟩ := ya.2 e
      exact no_strip_escape hb (recurrent_of_no_offer per hp hq block) per hp hq nz
        forbidden low (top.mono (fun x cx => (cut x cx).1)) _ quota
  have high (e : dx = true) : Capped C X := (xa.1 e).mono cut
  have cz : C z := .base (arm_root root _ _ _)
  exact block (reverse_offer per hp hq cz cap low high quota)

/-- There are positive paths from a fixed corner box to arbitrarily far
sites, staying strictly above both cuts. -/
def CornerExit (P : Site → Prop) (X Y : Site) (cut M : Int) : Prop :=
  ∀ L : Int, ∃ s t,
    Reach (fun x => ¬ P x ∧ cut < projection X x ∧ cut < projection Y x) s t ∧
    projection X s ≤ M ∧ projection Y s ≤ M ∧
      (L < projection X t ∨ L < projection Y t)

def SideExit (P : Site → Prop) (Y : Site) (M : Int) : Prop :=
  ∀ L : Int, ∃ s t, Reach (fun x => ¬ P x) s t ∧ projection Y s ≤ M ∧ L < projection Y t

theorem det_swap (det : determinant X Y ≠ 0) : determinant Y X ≠ 0 := by
  unfold determinant at *
  rw [Int.mul_comm Y.1,Int.mul_comm Y.2]
  omega

theorem det_nz (det : determinant X Y ≠ 0) : X ≠ O := by
  intro e
  simp [e,determinant,O] at det

/-- If the two arms exist, there is no path escaping from their near side
through the interior of the quadrant. The determinant need not be ±1. -/
theorem corner_barrier (det : determinant X Y ≠ 0)
    (a : ∃ t, Reach (Arm P Y z p q) z t ∧ projection X t ≤ r)
    (k : ∃ t, Reach (Arm P X z p q) z t ∧ projection Y t ≤ r)
    (exit : CornerExit P X Y r M)
    (deepX : M + radius X + armBudget p q X ≤ projection X z)
    (deepY : M + 1 + armBudget p q Y ≤ projection Y z) : False := by
  obtain ⟨x,path,lo⟩ := a
  obtain ⟨y,path',lo'⟩ := k
  let A (u : Site) := P u ∧ (M + radius X ≤ projection X u ∨ M < projection Y u)
  have ah : Reach A x y := by
    apply Reach.trans (y:=z)
    · apply path.symm.mono
      rintro u ⟨hu,h⟩
      exact ⟨hu,.inr (by omega)⟩
    · apply path'.mono
      rintro u ⟨hu,h⟩
      exact ⟨hu,.inl (by omega)⟩
  obtain ⟨L,bar⟩ := Planar.finite_path ah X Y
  obtain ⟨s,t,away,sx,sy,far⟩ := exit L
  have near : Planar.Near X Y (fun u => A u ∧ projection X u ≤ L ∧ projection Y u ≤ L) s := by
    rintro u ⟨⟨_,h⟩,_⟩
    omega
  have last : Planar.Far X Y (fun u => A u ∧ projection X u ≤ L ∧ projection Y u ≤ L) t := by
    rcases far with f|f
    · exact .inl (fun u h => Int.lt_of_le_of_lt h.2.1 f)
    · exact .inr (fun u h => Int.lt_of_le_of_lt h.2.2 f)
  obtain ⟨u,hu,off⟩ := Planar.barrier det bar away near last
    (fun _ h => Int.lt_of_le_of_lt lo h.2.1) (.inl (fun _ h => Int.lt_of_le_of_lt lo' h.2.2))
  exact off.1 hu.1.1

theorem corner_exclusion (hb : Stable b) (per : Axial b p q) (hp : 0 < p) (hq : 0 < q)
    (det : determinant X Y ≠ 0)
    (blockX : ¬ ReverseOffer b p q X Y dx) (blockY : ¬ ReverseOffer b p q Y X dy)
    (xa : Axis b P X Y dx (r+d)) (ya : Axis b P Y X dy (r+d))
    (local' : InnerQuota b P X Y r) (leX : (radius X : Int) ≤ d) (leY : (radius Y : Int) ≤ d)
    (exit : CornerExit P X Y (r+d) M) (margin : r+d ≤ M)
    (deepX : M + radius X + armBudget p q X ≤ projection X z)
    (deepY : M + 1 + armBudget p q Y ≤ projection Y z) : ¬ P z := by
  intro hz
  have a := contact_arm hb per hp hq (det_nz det) blockX xa ya local' leX hz (by omega)
  have k := contact_arm hb per hp hq (det_nz (det_swap det)) blockY ya xa local'.symm leY hz (by omega)
  exact corner_barrier det a k exit deepX deepY

/-- For a nonzero endpoint of a segment the contact component must extend
arbitrarily far in both longitudinal directions. The positive path is
chosen only after a finite transverse ceiling has been fixed. -/
theorem side_exclusion (per : Axial b p q) (hp : 0 < p) (hq : 0 < q)
    (det : determinant X Y ≠ 0)
    (block : ¬ ReverseOffer b p q X Y false)
    (block' : ¬ ReverseOffer b p q (neg X) Y false)
    (local' : ∀ x, P x → r + radius Y ≤ projection Y x → Quota b P x)
    (cap : Capped P Y) (exit : SideExit P Y M) (margin : r ≤ M)
    (deepY : M + 1 + armBudget p q Y ≤ projection Y z) : ¬ P z := by
  intro hz
  let C := Reach (Arm P Y z p q) z
  have cz : C z := .base (arm_root hz _ _ _)
  have top : Capped C Y := cap.mono (fun _ h => h.finish.1)
  have quota (x : Site) (cx : C x)
      (high : projection Y z - armBudget p q Y + radius Y ≤ projection Y x) : Quota b C x := by
    apply component_quota hz p q Y _ x cx high
    intro u h hu
    exact local' u h.finish.1 (by omega)
  have unbounded (A : Site) (no : ¬ ReverseOffer b p q A Y false) (L : Int) :
      ∃ x, C x ∧ projection A x < L := by
    apply Classical.byContradiction
    intro fail
    have low : Floored C A := ⟨L,fun x hx => Int.le_of_not_gt (fun e => fail ⟨x,hx,e⟩)⟩
    exact no (reverse_offer per hp hq cz top low (fun e => by contradiction) quota)
  obtain ⟨B,hB⟩ := cap
  obtain ⟨s,t,path,low,high⟩ := exit B
  obtain ⟨L,w⟩ := Planar.finite_path path X (neg X)
  obtain ⟨x,hx,left⟩ := unbounded X block (-L)
  obtain ⟨y,hy,right⟩ := unbounded (neg X) block' (-L)
  rw [projection_neg] at right
  have a := hx.symm.trans hy
  obtain ⟨u,f,g⟩ := Planar.barrier det a w
    (fun _ h => .inr (by have := h.2; omega))
    (.inr (fun _ h => Int.lt_of_le_of_lt (hB _ h.1) high))
    (fun _ h => by have k := h.2.2; rw [projection_neg] at k; omega)
    (.inr (fun _ h => by have := h.2.1; omega))
  exact g.1 f.1

end Arena.Point
