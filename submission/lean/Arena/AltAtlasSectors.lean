import Arena.AltAtlasCone
import Arena.TiltMax

/-! A finite list of full-front normals suffices. Outside the polar cone
the least majorant vanishes. Inside, arbitrary pointed sub-cones use the
cofinal-minimum barrier. This includes lines, half-planes and the plane. -/
namespace Arena.Alt
open Arena.Point Arena.Finite

variable {b g u : Field} {X Y n x y : Site} {p q K B : Nat} {S : List Site}

def frontList (b : Field) (p q : Nat) :=
  (fullNormals b p q).filter fun n => decide (n ≠ O)

def sensors (b : Field) (p q : Nat) : List Site :=
  (1,0) :: (0,1) :: frontList b p q

theorem sensor_axes (b : Field) (p q : Nat) : AxesIn (sensors b p q) :=
  ⟨by simp [sensors],by simp [sensors]⟩

theorem sensor_thin (b : Field) (p q : Nat) : ThinList (sensors b p q) := by
  intro n hn
  simp only [sensors,List.mem_cons] at hn
  rcases hn with rfl|rfl|e
  · decide
  · decide
  · exact of_decide_eq_true (List.mem_filter.mp e).2

theorem front_mem (h : n ∈ frontList b p q) : n ∈ sensors b p q :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)

theorem sensor_wedge (hp : 0 < p) (hq : 0 < q) (per : Axial b p q) (hb : Stable b)
    (pos : 0 < B) (agree : ∀ n ∈ sensors b p q, Aligned B n x y)
    (low : ∀ n ∈ frontList b p q, projection n x ≤ -(B:Int) ∧ projection n y ≤ -(B:Int)) :
    ∃ U V, Inside B (atlasSize (sensors b p q)) x y U ∧
      Inside B (atlasSize (sensors b p q)) x y V ∧ determinant U V ≠ 0 ∧ WeakCone b U V := by
  obtain ⟨X,Y,a,d,det⟩ := start_axes (sensor_axes b p q) agree
  have above (n : Site) (h : Inside B (atlasSize (sensors b p q)) x y n) :
      0 < projection n x := by have := h.2.1; omega
  have ok (m : Site) (hm : m ∈ (frontList b p q).map neg) :
      Inside B (atlasSize (sensors b p q)) x y m := by
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hm
    have := low n hn
    simp only [Inside,negative_radius,projection_neg]
    exact ⟨atlasSize_le (front_mem hn),by omega,by omega⟩
  obtain ⟨U,V,hu,hv,uv,cone⟩ := wedge_basis above det a d ok
  refine ⟨U,V,hu,hv,Int.ne_of_gt uv,?_⟩
  intro z zu zv
  apply (polar_iff per hb hp hq z).mpr
  intro n hn
  by_cases zero : n = O
  · simp [zero,projection,O]
  have mem : n ∈ frontList b p q := List.mem_filter.mpr ⟨hn,decide_eq_true zero⟩
  have := cone z zu zv (neg n) (List.mem_map.mpr ⟨n,mem,rfl⟩)
  rw [projection_neg] at this
  omega

def SameDeep (b u : Field) (X Y : Site) (D : Nat) : Prop :=
  determinant X Y ≠ 0 → WeakCone b X Y →
    ∃ k : Nat, ∀ x, D ≤ projection X x → D ≤ projection Y x → u x = k

theorem sectors_least (hp : 0 < p) (hq : 0 < q) (per : Axial b p q) (hb : Stable b)
    (rec' : Recurrent b) (hu : LeastMajorant b g u) (bound : ∀ x, u x ≤ K)
    (support : ∀ x, g x ≠ 0 → x ∈ S) :
    ∃ D : Nat, 0 < D ∧ Sectors (sensors b p q) D u := by
  let ns := sensors b p q
  let H := atlasSize ns
  have inner (X Y : Site) : ∃ T : Nat, ∀ D ≥ T, SameDeep b u X Y D := by
    by_cases ok : determinant X Y ≠ 0 ∧ WeakCone b X Y
    · obtain ⟨T,k,eq⟩ := constant_in hp hq per hb rec' hu bound support ok.1 ok.2
      exact ⟨T,fun D h _ _ => ⟨k,fun x a d => eq x (by omega) (by omega)⟩⟩
    · exact ⟨0,fun _ _ d h => False.elim (ok ⟨d,h⟩)⟩
  obtain ⟨C,c⟩ := Slope.finite_sync_ball
    (fun X D => ∀ Y, radius Y ≤ H → SameDeep b u X Y D)
    (fun X => Slope.finite_sync_ball _ (inner X) H) H
  let Out (n : Site) (D : Nat) := FullFront b n → ∀ x, D ≤ projection n x → u x = 0
  have outer (n : Site) : ∃ T : Nat, ∀ D ≥ T, Out n D := by
    by_cases front : FullFront b n
    · obtain ⟨T,eq⟩ := zero_outside hp hq per hb hu bound support front
      exact ⟨T,fun _ _ _ x h => eq x (by omega)⟩
    · exact ⟨0,fun _ _ h => False.elim (front h)⟩
  obtain ⟨A,a⟩ := Slope.finite_sync Out outer (frontList b p q)
  let D := A+C+1
  refine ⟨D,Nat.succ_pos _,?_⟩
  intro x y agree
  by_cases hit : ∃ n ∈ frontList b p q, D ≤ projection n x ∧ D ≤ projection n y
  · obtain ⟨n,mem,qx,qy⟩ := hit
    have full := (List.mem_filter.mp (List.mem_filter.mp mem).1).2
    have front := (fullFrontTest_iff per hb hp hq n).mp full
    have out := a D (by unfold D; omega) n mem front
    rw [out x qx,out y qy]
  · have low (n : Site) (mem : n ∈ frontList b p q) :
        projection n x ≤ -(D:Int) ∧ projection n y ≤ -(D:Int) :=
      (agree n (front_mem mem)).resolve_left (fun h => hit ⟨n,mem,h⟩)
    obtain ⟨U,V,hu,hv,det,weak⟩ := sensor_wedge hp hq per hb (Nat.succ_pos _) agree low
    obtain ⟨k,eq⟩ := c D (by unfold D; omega) U hu.1 V hv.1 det weak
    rw [eq x hu.2.1 hv.2.1,eq y hu.2.2 hv.2.2]

#print axioms sectors_least

end Arena.Alt
