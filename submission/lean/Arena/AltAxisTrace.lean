import Arena.AltAxisCost
import Arena.AltCylinder

/-! A one-sided cylinder trace in a physical cone. A physical field need
not have a global lower bound. On this cone, taking its maximum with a
sufficiently low constant preserves both its ceiling and the slope bound. -/
namespace Arena.Point
open Arena.Slope

variable {f : Face} {hi : Bool} {v X Y T : Site} {g h G : Signed}
  {b : Field} {r D : Nat} {V : Int} {P : Site → Prop}

theorem cone_trace (stable : Stable b) (per : Period b T) (ph : Physical b h)
    (sl : SlopeBound h D) (ceil : Ceiling (Cone X Y) g h r V)
    (lower : Lower (Side Y) g) (cg : Cyl T g) (tx : 0 < dot X T) (ty : dot Y T = 0) :
    ∃ u G, Trace u T G ∧ Physical b G ∧ SlopeBound G D ∧ (∀ x, h x ≤ u x) ∧
      ∀ x, (r:Int) ≤ projection Y x → G x ≤ V + g x := by
  obtain ⟨M,lo⟩ := lower
  let L := V - (M:Int)
  let u := fun x => max (h x) L
  have pu : Physical b u := ph.join (by simpa using (Physical.zero stable).plus L)
  have su : SlopeBound u D := by
    intro x y he
    have := sl x y he
    unfold u; omega
  have top (x : Site) (hx : Cone X Y r x) : u x ≤ V + g x := by
    have := ceil x hx
    have := lo x (show Side Y 0 x from Int.le_trans (Int.natCast_nonneg r) hx.2)
    unfold u L; omega
  obtain ⟨K,hK⟩ := pu.2
  obtain ⟨G,tr⟩ := trace_exists (fun x => show L ≤ u x from Int.le_max_right ..) hK T
  refine ⟨u,G,tr,tr.physical per pu,tr.slope su,fun _ => Int.le_max_left ..,?_⟩
  intro x hx
  apply tr.upper
  refine ⟨((r:Int)-dot X x).toNat,?_⟩
  intro j hj
  have large := Int.mul_le_mul_of_nonneg_left (show 1 ≤ dot X T by omega) (Int.natCast_nonneg j)
  rw [Int.mul_one] at large
  have inside : Cone X Y r (shift x (times j T)) := by
    change (r:Int) ≤ dot X _ ∧ (r:Int) ≤ dot Y _
    rw [dot_shift,dot_shift,dot_times,dot_times,ty,Int.mul_zero,Int.add_zero]
    exact ⟨by omega,hx⟩
  have := top _ inside
  rwa [cg.multiple] at this

theorem axis_bounded (low : ∀ x, P x → 0 ≤ projection (faceAxis f hi) x)
    (cap : Capped P (faceAxis f hi)) :
    ∃ B : Nat, ∀ x, P x → (f.Y x).natAbs ≤ B := by
  obtain ⟨U,hU⟩ := cap
  obtain ⟨B,hB⟩ := f.coord_error
  refine ⟨B+U.natAbs,?_⟩
  intro x hx
  have e : projection (faceAxis f hi) x = orient hi * projection f.axisY x := by
    change dot (faceAxis f hi) x = orient hi * dot (liftSlope f.p f.q (Slope.normal f.t)) x
    rw [faceAxis_eval,lift_pairing,normal_dot]
  have a := low x hx
  have d := hU x hx
  rw [e] at a d
  have by' : (projection f.axisY x).natAbs ≤ U.natAbs := by
    cases hi <;> simp [orient] at a d <;> omega
  have := (hB x).2
  have large : (f.Y x).natAbs ≤ (f.area*f.Y x).natAbs := by
    rw [Int.natAbs_mul]
    have := Nat.mul_le_mul_right (f.Y x).natAbs
      (show 1 ≤ f.area.natAbs by have := f.area_pos; omega)
    simpa using this
  omega

theorem trace_caps (tr : Trace h f.T G) (tx : 0 < dot X f.T)
    (low : ∀ x, P x → 0 ≤ projection (faceAxis f hi) x)
    (cap : Capped P (faceAxis f hi)) (strict : ∀ x, P x → G x < h x) : Capped P X := by
  obtain ⟨B,hB⟩ := axis_bounded low cap
  let R := f.reach 0 B
  obtain ⟨n,stop⟩ := tr.on_ball R
  refine ⟨↑(radius X*R) + n*dot X f.T,?_⟩
  intro x hx
  have hr : radius (f.slice x) ≤ R := f.slice_radius (hB x hx)
  have small : f.Z x < n := by
    apply Int.lt_of_not_ge
    intro hn
    have e := stop (f.Z x).toNat (by omega) (f.slice x) hr
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ f.Z x),f.slice_restore,f.slice_eq tr.period] at e
    have := strict x hx
    omega
  have := Int.mul_le_mul_of_nonneg_right (Int.le_of_lt small) (Int.le_of_lt tx)
  have := dot_bound X (f.slice x) hr
  have eq := congrArg (dot X) (f.slice_restore x)
  rw [dot_shift,dot_times] at eq
  change dot X x ≤ _
  omega

end Arena.Point
