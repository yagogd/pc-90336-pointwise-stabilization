import Arena.PointSeed

/-! At the zero vertex both coordinate directions are available from
every residue. Two pulls force a contact into a bounded corner section. -/
namespace Arena.Point

variable {b : Field} {P : Site → Prop} {p q B : Nat} {n x y z u X Y : Site}

def ConePolar (b : Field) (X Y : Site) : Prop :=
  ∀ u, 0 ≤ projection X u → 0 ≤ projection Y u → StrongPolar b u

def SidePolar (b : Field) (Y : Site) : Prop :=
  ∀ u, 0 ≤ projection Y u → StrongPolar b u

theorem axis_dir (det : determinant X Y ≠ 0) :
    ∃ u, 0 < projection X u ∧ projection Y u = 0 := by
  let v : Site := (Y.2,-Y.1)
  have ex : projection X v = determinant X Y := by simp only [projection,v,determinant]; grind
  have ey : projection Y v = 0 := by simp only [projection,v]; grind
  have sq : 0 < determinant X Y * determinant X Y := by
    by_cases h : 0 < determinant X Y
    · exact Int.mul_pos h h
    · have h' : 0 < -determinant X Y := by omega
      simpa only [Int.neg_mul_neg] using Int.mul_pos h' h'
  exact ⟨sc (determinant X Y) v,by rw [projection_sc,ex]; exact sq,
      by rw [projection_sc,ey,Int.mul_zero]⟩

theorem ConePolar.horizontal (polar : ConePolar b X Y) (hp : 0 < p) (hq : 0 < q)
    (hb : Stable b) (per : Axial b p q) (det : determinant X Y ≠ 0) :
    Alt.StripAll b (neg X) Y := by
  obtain ⟨v,x,y⟩ := axis_dir det
  apply Alt.stripAll_of_noHalfFort hp hq hb per
  intro n hn
  apply polar v (Int.le_of_lt x) (Int.le_of_eq y.symm)
  rw [Alt.opposite_dot,projection_neg,y,Int.mul_zero,Int.add_zero,Int.mul_neg,Int.neg_neg]
  exact Int.mul_pos hn x

theorem ConePolar.symm (polar : ConePolar b X Y) : ConePolar b Y X :=
  fun u h k => polar u k h

theorem SidePolar.cone (polar : SidePolar b Y) (X : Site) : ConePolar b X Y :=
  fun u _ k => polar u k

theorem neg_swap (det : determinant X Y ≠ 0) : determinant (neg X) Y ≠ 0 := by
  intro e
  simp only [determinant,neg,Int.neg_mul] at e
  unfold determinant at det
  omega

theorem negative_radius (X : Site) : radius (neg X) = radius X := by
  simp [radius,neg]

/-- Pull a contact backwards to the first coordinate in a short section.
A restriction by the target cut preserves all interior quota conditions. -/
theorem pull_contact (esc : Alt.Escape b B (neg X) Y x) (t : Int)
    (base : P x) (low : t ≤ projection X x)
    (quota : ∀ z, P z → t + radius X ≤ projection X z →
      -(B:Int) ≤ projection Y z - projection Y x → projection Y z - projection Y x ≤ B →
      Quota b P z) :
    ∃ y, P y ∧ t ≤ projection X y ∧ projection X y < t + radius X ∧
      -(B:Int) ≤ projection Y y - projection Y x ∧ projection Y y - projection Y x ≤ B := by
  apply Classical.byContradiction
  intro none
  let Q (z : Site) := P z ∧ t ≤ projection X z
  have closed (z : Site) (hz : Q z) (room : Alt.HalfStrip B (neg X) Y x z) :
      Quota b Q z := by
    have big : t + radius X ≤ projection X z :=
      Int.le_of_not_gt (fun e => none ⟨z,hz.1,hz.2,e,room.2⟩)
    apply (quota z hz.1 big room.2.1 room.2.2).mono
    exact fun y e hy => ⟨hy,by have := projection_step X e.symm; omega⟩
  obtain ⟨z,hz,_,far⟩ := esc Q ⟨base,low⟩ closed (projection X x - t + 1)
  rw [projection_neg,projection_neg] at far
  have := hz.2
  omega

theorem zero_corner_contact (hp : 0 < p) (hq : 0 < q) (hb : Stable b) (per : Axial b p q)
    (det : determinant X Y ≠ 0) (polar : ConePolar b X Y) :
    ∃ C K : Nat, ∀ r : Int, ∀ P : Site → Prop, InnerQuota b P X Y r →
      ∀ z, P z → r+C ≤ projection X z → r+C ≤ projection Y z →
      ∃ s, P s ∧ SeedBox X Y r (r+K) s := by
  obtain ⟨a,px⟩ := polar.horizontal hp hq hb per det
  obtain ⟨d,py⟩ := polar.symm.horizontal hp hq hb per (det_swap det)
  let C := a+d+radius X+radius Y+2
  let K := 2*C+radius X+radius Y
  refine ⟨C,K,?_⟩
  intro r P quota z hit deepx deepy
  let tx := r+d+radius X+1
  let ty := r+radius Y+1
  obtain ⟨w,hw,lx,ux,ly,_⟩ := pull_contact (px z) tx hit
      (by unfold tx C at *; omega) (by
        intro u hu high low _
        apply quota _ hu
        · unfold tx at high; omega
        · unfold C at deepy; omega)
  obtain ⟨s,hs,a',d',l,r'⟩ := pull_contact (py w) ty hw
      (by unfold ty C at *; omega) (by
        intro u hu high low _
        apply quota _ hu
        · unfold tx at lx; omega
        · unfold ty at high; omega)
  refine ⟨s,hs,?_⟩
  unfold tx ty K C SeedBox at *
  omega

/-- At the zero endpoint of a segment the first pull is chosen according
to the sign of X. The other pull uses no longitudinal restriction. -/
theorem zero_side_contact (hp : 0 < p) (hq : 0 < q) (hb : Stable b) (per : Axial b p q)
    (det : determinant X Y ≠ 0) (polar : SidePolar b Y) :
    ∃ C K : Nat, ∀ r : Int, ∀ P : Site → Prop,
      (∀ x, P x → r+radius Y ≤ projection Y x → Quota b P x) →
      ∀ z, P z → r+C ≤ projection Y z →
      ∃ s, P s ∧ -(K:Int) ≤ projection X s ∧ projection X s ≤ K ∧
        r ≤ projection Y s ∧ projection Y s ≤ r+K := by
  obtain ⟨a,pa⟩ := (polar.cone X).horizontal hp hq hb per det
  obtain ⟨d,pd⟩ := (polar.cone (neg X)).horizontal hp hq hb per (neg_swap det)
  obtain ⟨w,pw⟩ := (polar.cone X).symm.horizontal hp hq hb per (det_swap det)
  let C := a+d+radius Y+1
  let K := w+radius X+radius Y
  refine ⟨C,K,?_⟩
  intro r P quota z hit deep
  have first : ∃ t, P t ∧ -(radius X:Int) ≤ projection X t ∧
      projection X t ≤ radius X ∧ r ≤ projection Y t := by
    by_cases pos : 0 ≤ projection X z
    · obtain ⟨t,ht,lo,hi,l,_⟩ := pull_contact (pa z) 0 hit pos
        (fun u hu _ low _ => quota u hu (by unfold C at deep; omega))
      exact ⟨t,ht,by omega,by omega,by unfold C at deep; omega⟩
    · obtain ⟨t,ht,lo,hi,l,_⟩ := pull_contact (pd z) 0 hit
          (by rw [projection_neg]; omega)
          (fun u hu _ low _ => quota u hu (by unfold C at deep; omega))
      rw [projection_neg] at lo hi
      rw [negative_radius] at hi
      exact ⟨t,ht,by omega,by omega,by unfold C at deep; omega⟩
  obtain ⟨t,ht,lo,hi,low⟩ := first
  obtain ⟨s,hs,l,k,e,f⟩ := pull_contact (pw t) r ht low
      (fun u hu high _ _ => quota u hu high)
  unfold K
  exact ⟨s,hs,by omega,by omega,l,by omega⟩

end Arena.Point
