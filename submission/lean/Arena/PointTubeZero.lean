import Arena.PointTubeEscape

/-!
A zero-cost end of a strip is not assumed to be vertically bounded.
Polarity on the entire half-plane first rules out both tie orientations.
The strip games in the two horizontal directions then imply qualitative
boundedness, so the same explicit arm budget as at a positive end applies.
-/
namespace Arena.Point

open Arena.Slope

variable {b : Field} {c : Signed} {A B P Q : Site → Prop}
    {x y z v w u X Y : Site} {p q M K : Nat} {r h m : Int}

theorem SidePolar.no_reverse (pol : SidePolar b Y) (hp : 0 < p) (hq : 0 < q)
    (det : determinant X Y ≠ 0) : ¬ ReverseOffer b p q X Y false := by
  rintro ⟨I,H,⟨a,ha⟩,⟨L,quota⟩,_⟩
  let F := primary p q Y H
  let G := secondary p q X L
  obtain ⟨D,slope⟩ := (show Affine p q (fullSlope p q X) G from by
    intro x i
    dsimp only [G,secondary]
    rw [rep_move]
    have eq := affine_dot p q X x i
    change projection X _ = projection X _ + _ at eq
    rw [eq]; omega).slope_bound hp hq
  let J := fun x => ((D:Int)+1)*F x + G x
  let P := fun x => I (repOf p q x) ∧ J a ≤ J x
  have good (x : Site) (hx : P x) : Quota b P x := by
    apply (quota x hx.1).mono
    intro y e hy
    obtain ⟨iy,le,tie⟩ := allowed_iff.mp hy
    change F x ≤ F y at le
    change F x = F y → G x ≤ G y at tie
    refine ⟨iy,Int.le_trans hx.2 ?_⟩
    unfold J
    by_cases same : F x = F y
    · have := tie same; rw [same]; omega
    · have gap := Int.mul_le_mul_of_nonneg_left (show F x + 1 ≤ F y by omega)
        (show 0 ≤ (D:Int)+1 by omega)
      rw [Int.mul_add,Int.mul_one] at gap
      have := slope y x e.symm
      omega
  obtain ⟨T,fort,eq⟩ := (quota_supported good).fort ⟨a,ha,Int.le_refl _⟩
  let n := shift X (times (-((D:Int)+1)) Y)
  obtain ⟨u,ux,uy⟩ := axis_dir det
  have nu : 0 < projection n u := by
    unfold n
    change 0 < dot _ _
    rw [dot_symm,dot_shift,dot_times,dot_symm _ X,dot_symm _ Y]
    change 0 < projection X u + _ * projection Y u
    rw [uy,Int.mul_zero,Int.add_zero]
    exact ux
  obtain ⟨R,bound⟩ := finite_signed_bound (fun z => ((D:Int)+1)*H z - L z) (p+q)
  apply pol u (Int.le_of_eq uy.symm) n nu
  refine ⟨T,J a - R,fort,?_⟩
  intro x tx
  have cmp := ((eq x).mp tx).2
  have := bound (repOf p q x)
    (by have := rep_radius hp hq x; unfold Box; unfold radius at this; omega)
  change J a - R ≤ dot n x
  unfold n
  rw [dot_symm,dot_shift,dot_times,dot_symm _ X,dot_symm _ Y,Int.neg_mul]
  change J a - R ≤ projection X x + -(_ * projection Y x)
  have ex : J x = ((D:Int)+1)*H (repOf p q x) - L (repOf p q x) +
      (projection X x + -(((D:Int)+1)*projection Y x)) := by
    simp only [J,F,G,primary,secondary,Int.mul_sub]; omega
  omega

theorem strip_component (game : Alt.Escape b K X Y z)
    (quota : ∀ x, P x → r + radius Y ≤ projection Y x → Quota b P x)
    (hit : P z) (deep : r + radius Y + K ≤ projection Y z)
    (L : Int) :
    ∃ t, Reach (fun a => P a ∧ (projection Y a - projection Y z).natAbs ≤ K + radius Y) z t ∧
      L < projection X t := by
  let C := Reach (fun a => P a ∧ (projection Y a - projection Y z).natAbs ≤ K + radius Y) z
  have root : C z := .base ⟨hit,by simp⟩
  have inside (x : Site) (hx : C x) (room : Alt.HalfStrip K X Y z x) :
      Quota b C x := by
    have := room.2
    apply (quota x hx.finish.1 (by omega)).mono
    intro y e hy
    exact hx.step e ⟨hy,by have := projection_step Y e; have := projection_step Y e.symm; omega⟩
  obtain ⟨t,ct,_,high⟩ := game C root inside (L-projection X z+1)
  exact ⟨_,ct,by omega⟩

theorem SidePolar.capped (pol : SidePolar b Y) (hp : 0 < p) (hq : 0 < q)
    (hb : Stable b) (per : Axial b p q) (det : determinant X Y ≠ 0)
    (quota : ∀ x, P x → r + radius Y ≤ projection Y x → Quota b P x)
    (exit : SideExit P Y m) (margin : r ≤ m) : Capped P Y := by
  obtain ⟨a,l⟩ := (pol.cone X).horizontal hp hq hb per det
  obtain ⟨d,k⟩ := (pol.cone (neg X)).horizontal hp hq hb per (neg_swap det)
  rw [show neg (neg X) = X by simp [neg]] at k
  let W := a + d + radius Y
  refine ⟨m+W,?_⟩
  intro z hz
  apply Int.le_of_not_gt
  intro high
  obtain ⟨x,y,path,near,far⟩ := exit (projection Y z + W)
  obtain ⟨U,walk⟩ := Planar.finite_path path X (neg X)
  obtain ⟨s,ls,small⟩ := strip_component (l z) quota hz (by dsimp [W] at high; omega) U
  obtain ⟨t,rt,large⟩ := strip_component (k z) quota hz (by dsimp [W] at high; omega) U
  rw [projection_neg] at small
  let Q (v : Site) := P v ∧ (projection Y v - projection Y z).natAbs ≤ W
  have across : Reach Q s t :=
    (ls.symm.mono (Q:=Q) (fun _ h => ⟨h.1,by have := h.2; dsimp [W]; omega⟩)).trans
      (rt.mono (fun _ h => ⟨h.1,by have := h.2; dsimp [W]; omega⟩))
  obtain ⟨w,hit,off⟩ := Planar.barrier det across walk
    (fun v hv => .inr (by have := hv.2; omega))
    (.inr (fun v hv => by have := hv.2; omega))
    (fun _ h => by have := h.2.2; rw [projection_neg] at this; omega)
    (.inr (fun _ h => by have := h.2.1; omega))
  exact off.1 hit.1

theorem SidePolar.exclusion (pol : SidePolar b Y) (hp : 0 < p) (hq : 0 < q)
    (hb : Stable b) (per : Axial b p q) (det : determinant X Y ≠ 0)
    (quota : ∀ x, P x → r + radius Y ≤ projection Y x → Quota b P x)
    (exit : SideExit P Y m) (margin : r ≤ m)
    (deep : m + 1 + armBudget p q Y ≤ projection Y z) : ¬ P z :=
  side_exclusion per hp hq det (pol.no_reverse hp hq det) (pol.no_reverse hp hq (neg_swap det))
    quota (pol.capped hp hq hb per det quota exit margin) exit margin deep

end Arena.Point
