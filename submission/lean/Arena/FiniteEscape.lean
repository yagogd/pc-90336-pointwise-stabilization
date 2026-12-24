import Arena.FiniteMaskTest
import Arena.AltStrip
import Arena.PointDecline

/-! Half-strip escape is equivalent to absence of a finitely supported
obstruction inside the strip. Outside the strip every site is available
for free. The marked bit is the starting site. -/

namespace Arena.Finite

open Point Alt

namespace StripEscape

def names (X Y : Site) := Mask.basis [X] [Y]

def inside (X Y : Site) (B : Nat) : Region :=
  fun z => decide (-(B : Int) ≤ projection X z ∧ (projection Y z).natAbs ≤ B)

def outside (X Y : Site) (B : Nat) : Region := fun z => !(inside X Y B z)

def cost (b : Field) (X Y : Site) (B : Nat) : Signed :=
  fun z => if inside X Y B z = true then (b z : Int) else -1

def mark : Region := fun z => decide (z = O)

def test (b : Field) (p q : Nat) (X Y : Site) (B : Nat) : Bool :=
  !(maskRequestTest (names X Y) p q (B+1) (cost b X Y B)
    (fun _ => false) (outside X Y B) mark [Y] B)

variable {b c : Field} {p q B : Nat} {X Y x y z i : Site}

theorem inside_iff :
    inside X Y B z = true ↔ -(B : Int) ≤ projection X z ∧ (projection Y z).natAbs ≤ B :=
  by simp [inside]

theorem strip_iff : HalfStrip B X Y O z ↔ inside X Y B z = true := by
  have zero (n : Site) : projection n O = 0 := by simp [projection,O]
  rw [inside_iff,HalfStrip,zero,zero]
  omega

theorem outside_iff : outside X Y B z = true ↔ ¬ HalfStrip B X Y O z := by
  simp [outside,strip_iff]

theorem inside_uniform (X Y : Site) (B p q : Nat) :
    Uniform (names X Y) p q (B+1) (inside X Y B) := by
  intro u v s
  apply Bool.eq_iff_iff.mpr
  rw [inside_iff,inside_iff]
  have hX : X ∈ names X Y := Mask.basis_left (.head _)
  have hY : Y ∈ names X Y := Mask.basis_right (.head _)
  exact and_congr (uniform_clip s hX (by omega)).1 (uniform_strip s hY (by omega))

theorem mark_uniform (X Y : Site) (B p q : Nat) :
    Uniform (names X Y) p q (B+1) mark := by
  intro u v s
  have zero : radius O < B+1 := by simp [radius,O]
  by_cases hu : u = O
  · rw [Mask.same_small s (hu.symm ▸ zero)]
  by_cases hv : v = O
  · rw [Mask.same_small s.symm (hv.symm ▸ zero)]
  simp [mark,hu,hv]

theorem cost_uniform (hp : 0 < p) (hq : 0 < q) (per : Axial b p q) (X Y : Site) (B : Nat) :
    Uniform (names X Y) p q (B+1) (cost b X Y B) :=
  (inside_uniform X Y B p q).combine (uniform_periodic per hp hq _ _)
    (fun u n => if u = true then (n:Int) else -1)

theorem free (b : Field) {T : Site → Prop} (out : ¬ HalfStrip B X Y O z) :
    SQuota (cost b X Y B) T z := by
  rw [SQuota,cost,ite_eq_right (mt strip_iff.mpr out)]
  have := off_le_one T (E z)
  have := off_le_one T (W z)
  have := off_le_one T (N z)
  have := off_le_one T (S z)
  unfold incoming
  omega

theorem charged {T : Site → Prop} (room : HalfStrip B X Y O z) :
    SQuota (cost b X Y B) T z ↔ Quota b T z := by
  rw [SQuota,cost,ite_eq_left (strip_iff.mp room),Point.Quota]
  omega

theorem escape_disjoint (esc : Escape b B X Y O)
    (req : MaskRequest (cost b X Y B) (fun _ => false) (outside X Y B) mark [Y] B) :
    False := by
  obtain ⟨T,⟨z,hz,markz⟩,ad,_,R,eq⟩ := req
  have ez : z = O := of_decide_eq_true markz
  subst z
  have pay : ∀ u, T u → HalfStrip B X Y O u → Quota b T u :=
    fun u hu hi => (charged hi).mp (ad _ hu).2
  obtain ⟨u,hu,room,far⟩ := esc T hz pay (↑(radius X * R) + 1)
  have small : radius u ≤ R := Nat.le_of_not_gt fun big =>
    outside_iff.mp ((eq _ big).mp hu) room
  have bound := Nat.le_trans (projection_size X u) (Nat.mul_le_mul_left _ small)
  have zero : projection X O = 0 := by simp [projection,O]
  omega

theorem request (det : determinant X Y ≠ 0) (fail : ¬ Escape b B X Y O) :
    MaskRequest (cost b X Y B) (fun _ => false) (outside X Y B) mark [Y] B := by
  classical
  unfold Escape at fail
  obtain ⟨P,hP⟩ := Classical.not_forall.mp fail
  obtain ⟨start,hP⟩ := Classical.not_forall.mp hP
  obtain ⟨pay,stop⟩ := Classical.not_forall.mp hP
  obtain ⟨K,bad⟩ := Classical.not_forall.mp stop
  have nY : Y ≠ O := by
    rintro rfl
    simp [determinant,O] at det
  let T (u : Site) := P u ∨ ¬ HalfStrip B X Y O u
  refine ⟨T,⟨O,.inl start,by simp [mark]⟩,?_,?_,(radius X + radius Y)*(B + K.natAbs),?_⟩
  · intro u hu
    refine ⟨Bool.false_ne_true,?_⟩
    by_cases room : HalfStrip B X Y O u
    · have h : Quota b P u := pay _ (hu.resolve_right (fun h => h room)) room
      exact (charged room).mpr (h.mono (fun _ _ hp => Or.inl hp))
    · exact free b room
  · intro u out
    rw [outside_iff]
    have no : ¬ HalfStrip B X Y O u := fun h =>
      out (.inr ⟨Y,.head _,nY,(inside_iff.mp (strip_iff.mp h)).2⟩)
    exact ⟨fun _ => no,Or.inr⟩
  · intro u big
    rw [outside_iff]
    refine ⟨fun hu room => ?_,Or.inr⟩
    have low : projection X u - projection X O < K :=
      Int.lt_of_not_ge (fun e => bad ⟨u,hu.resolve_right (fun h => h room),room,e⟩)
    have zero : projection X O = 0 := by simp [projection,O]
    have bounds := inside_iff.mp (strip_iff.mp room)
    exact Nat.not_le_of_lt big (NearBox.radius_bound det ⟨by omega,by omega⟩)

theorem test_iff (hp : 0 < p) (hq : 0 < q) (per : Axial b p q) (det : determinant X Y ≠ 0) :
    test b p q X Y B = true ↔ Escape b B X Y O := by
  have out : Uniform (names X Y) p q (B+1) (outside X Y B) :=
    (inside_uniform X Y B p q).map Bool.not
  rw [test,Bool.not_eq_true',← Bool.not_eq_true,maskRequestTest_iff hp hq
    (cost_uniform hp hq per X Y B) (uniform_constant _ _ _ _ false) out (mark_uniform X Y B p q)]
  exact ⟨fun h => Classical.byContradiction (fun e => h (request det e)),escape_disjoint⟩

theorem move (esc : Escape b B X Y x) (eq : shift x i = y)
    (agree : ∀ u, c (shift u i) = b u) : Escape c B X Y y := by
  subst y
  have strip (u : Site) :
      HalfStrip B X Y (shift x i) (shift u i) ↔ HalfStrip B X Y x u := by
    simp only [HalfStrip,projection_shift]
    omega
  intro P start h K
  let Q u := P (shift u i)
  have pay (u : Site) (hu : Q u) (room : HalfStrip B X Y x u) : Quota b Q u := by
    have e : Quota c P (shift u i) := h _ hu ((strip u).mpr room)
    change b u + incoming (fun v => off P (shift v i)) u ≤ 3
    rw [shift_inc,← agree]
    exact e
  obtain ⟨u,hu,room,far⟩ := esc Q start pay K
  refine ⟨_,hu,(strip u).mpr room,?_⟩
  rw [projection_shift,projection_shift]
  omega

theorem shifted (b : Field) (x : Site) :
    Escape (fun u => b (shift u x)) B X Y O ↔ Escape b B X Y x := by
  refine ⟨fun h => move h (O_shift x) (fun _ => rfl),?_⟩
  intro h
  apply move (i:=neg x) h
  · simp [shift,neg,O]; omega
  · intro u
    have e : shift (neg x) x = O := by simp [shift,neg,O]; omega
    rw [shift_assoc,e,shift_O]

theorem shifted_axial (per : Axial b p q) (x : Site) : Axial (fun u => b (shift u x)) p q := by
  intro u i j
  change b (shift (shift u (i*(p:Int),j*(q:Int))) x) = _
  rw [shift_assoc,shift_comm _ x,← shift_assoc,per.period i j]

end StripEscape

def stripAllTest (b : Field) (p q : Nat) (X Y : Site) (B : Nat) : Bool :=
  (residuesBox p q).all fun x => StripEscape.test (fun u => b (shift u x)) p q X Y B

theorem stripAllTest_iff {b : Field} {p q B : Nat} {X Y : Site}
    (hp : 0 < p) (hq : 0 < q) (per : Axial b p q) (det : determinant X Y ≠ 0) :
    stripAllTest b p q X Y B = true ↔ ∀ x, Escape b B X Y x := by
  unfold stripAllTest
  rw [List.all_eq_true]
  have atSite (x : Site) : StripEscape.test (fun u => b (shift u x)) p q X Y B = true ↔
      Escape b B X Y x :=
    (StripEscape.test_iff hp hq (StripEscape.shifted_axial per x) det).trans
      (StripEscape.shifted b x)
  constructor
  · intro all x
    have esc := (atSite _).mp (all _ (repOf_mem hp hq x))
    exact StripEscape.move (i:=Slope.lattice p q (Slope.cell p q x)) esc
      (Slope.move_rep hp hq x) (per.period (Slope.cell p q x).1 (Slope.cell p q x).2)
  · exact fun all x _ => (atSite x).mpr (all x)

end Arena.Finite
