import Arena.PointCoverExists
import Arena.PointCandidates

/-!
Arbitrarily long growth in tubes of bounded width is certified by a
finite seed reproducing a translate of itself. Neither the tube nor its
base height needs to be fixed in the sequence of growth witnesses.
-/
namespace Arena.Point

open Arena.Slope

def LongTubes (c : Signed) (A : Site → Prop) (X Y : Site) (r : Int) : Prop :=
  ∃ W : Nat, ∀ L : Int, ∃ (h : Int) (B U : Site → Prop) (z : Site), r ≤ h ∧
    (∀ x, B x → Fire c A x ∧ projection Y x < h) ∧
    (∀ x y, Grow c B U x → Grow c B U y → h ≤ projection Y x → h ≤ projection Y y →
      projection X x ≤ projection X y + W) ∧ Grow c B U z ∧ h + L ≤ projection Y z

variable {b : Field} {c : Signed} {A B U T : Site → Prop} {x y z v w X Y : Site}
variable {p q N R : Nat} {P Q : List Site} {r h : Int}

theorem filtered_choice (p : Site → Bool) (L : List Site) : L.filter p ∈ choices L := by
  induction L with
  | nil => simp [choices]
  | cons x L ih =>
    change _ ∈ choices L ++ (choices L).map (x :: ·)
    rw [List.filter_cons]
    split
    · exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_,ih,rfl⟩))
    · exact List.mem_append.mpr (.inl ih)

theorem section_grows (gz : Grow c B U z) (high : h ≤ projection Y z)
    (below : ∀ x, B x → projection Y x < h)
    (cover : ∀ x, Grow c B U x → h ≤ projection Y x →
      projection Y x ≤ h + radius Y → x ∈ P) :
    Grow c (fun x => x ∈ P) (fun x => h ≤ projection Y x) z := by
  refine gz.trim (Q:=fun y => h ≤ projection Y y) high ?_
  intro x hx gx out
  have far : h + radius Y < projection Y x :=
    Int.lt_of_not_ge (fun e => out (cover x gx hx e))
  refine ⟨fun bx => Int.not_le_of_gt (below _ bx) hx,fun _ => ⟨hx,Int.le_refl _,?_⟩⟩
  intro y e _
  have := projection_step Y e.symm
  omega

theorem LongTubes.shoots (growth : LongTubes c A X Y r)
    (det : determinant X Y ≠ 0) (stable : ∀ x, r ≤ projection Y x → c x ≤ 3)
    (pos : 0 < projection Y v) (null : projection X v = 0)
    (per : ∀ x, r ≤ projection Y x → c x ≤ c (shift x v)) :
    Shoots c A Y := by
  classical
  obtain ⟨W,tubes⟩ := growth
  let R := (radius X + radius Y)*(W + radius Y)
  let L := fortSquare R
  let n := (choices L).length
  obtain ⟨h,B,U,z,base,below,narrow,gz,top⟩ := tubes ((n:Int)*projection Y v)
  let H := fun j : Nat => h + (j:Int)*projection Y v
  let slice := fun (j : Nat) (x : Site) =>
    Grow c B U x ∧ H j ≤ projection Y x ∧ projection Y x ≤ H j + radius Y
  have start (j : Nat) : h ≤ H j := by
    have := Int.mul_nonneg (Int.natCast_nonneg j) (Int.le_of_lt pos)
    unfold H; omega
  obtain ⟨b,low,path⟩ := gz.reaches (fun x => projection Y x < h) (fun x h => (below x h).2)
    (fun x _ hx => stable x (by omega))
  have hit (j : Nat) (hj : j ≤ n) : ∃ x, slice j x := by
    have cmp := Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hj) (Int.le_of_lt pos)
    obtain ⟨x,g,lo,hi⟩ := path.gate Y (H j) (Int.le_trans (Int.le_of_lt low) (start j))
      (by unfold H; omega)
    exact ⟨x,g.finish,lo,hi⟩
  obtain ⟨a,ga,la,ua⟩ := hit 0 (Nat.zero_le _)
  simp only [H,Int.natCast_zero,Int.zero_mul,Int.add_zero] at la ua
  let center (j : Nat) := shift a (times j v)
  have size (j : Nat) (x : Site) (hx : slice j x) :
      radius (vec (center j) x) ≤ R := by
    obtain ⟨gx,lx,ux⟩ := hx
    have cmp := Int.le_trans (start j) lx
    have one := narrow x a gx ga cmp la
    have two := narrow a x ga gx la cmp
    apply NearBox.radius_bound det
    simp only [NearBox,center,projection_vec,projection_shift,projection_times,null,Int.mul_zero,
      Int.add_zero]
    unfold H at lx ux
    omega
  let code := fun j => L.filter (fun x => decide (slice j (shift (center j) x)))
  obtain ⟨i,j,lt,small,eq⟩ := finite_repeat (choices L) code (fun _ => filtered_choice _ _)
  let step := times (↑(j-i) : Int) v
  have increase : 0 < projection Y step := by
    rw [show step = _ from rfl,projection_times]
    exact Int.mul_pos (by omega) pos
  have pattern (x : Site) (hx : slice i x) : slice j (shift x step) := by
    let y := vec (center i) x
    have mem : y ∈ code i := List.mem_filter.mpr
      ⟨radius_mem (size i x hx),decide_eq_true (by rw [show y = _ from rfl,plus_vec]; exact hx)⟩
    rw [eq] at mem
    have same : shift (center j) y = shift x step := by
      have e : center j = shift (center i) step := by
        unfold center step
        rw [shift_assoc,← times_add,show (i:Int)+↑(j-i) = j by omega]
      rw [e,shift_assoc,shift_comm step y,← shift_assoc,show y = _ from rfl,plus_vec]
    rw [← same]
    exact of_decide_eq_true (List.mem_filter.mp mem).2
  obtain ⟨P,hP⟩ := section_list (slice i) (radius (center i)+R) (by
    intro x hx
    have bd := radius_add (center i) (vec (center i) x)
    rw [plus_vec] at bd
    exact Nat.le_trans bd (Nat.add_le_add (Nat.le_refl _) (size i x hx)))
  refine ⟨H i,step,P,increase,?_,?_,?_,?_⟩
  · intro x high
    exact period_iterate per pos (j-i) x (Int.le_trans base (Int.le_trans (start i) high))
  · intro x hx
    exact ((hP x).mp hx).1.trans (fun y by' => (below y by').1) (fun _ _ => ⟨trivial,Int.le_refl _⟩)
  · intro x hx
    have s := (hP x).mp hx
    apply section_grows (pattern x s).1
    · rw [projection_shift]
      have := s.2.1
      omega
    · exact fun y by' => Int.lt_of_lt_of_le (below y by').2 (start i)
    · exact fun y gy ly uy => (hP y).mpr ⟨gy,ly,uy⟩
  · obtain ⟨x,hx⟩ := hit i (Nat.le_trans (Nat.le_of_lt lt) small)
    exact ⟨x,(hP _).mpr hx⟩

end Arena.Point
