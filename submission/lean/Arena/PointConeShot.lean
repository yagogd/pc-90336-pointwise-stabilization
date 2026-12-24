import Arena.PointTubeZero

/-!
A finite angular escape certificate. The value −1 at an exterior
point prevents entry there, even when all four neighbours are active.
No computable bound on the width of the generating tube is assumed.
-/
namespace Arena.Point

open Arena.Slope

def coneTable (c : Signed) (X Y : Site) (r : Int) : Signed :=
  fun x => if r < projection X x ∧ r < projection Y x then c x else -1

def ConeShot (c : Signed) (A : Site → Prop) (X Y : Site) (r M : Int) : Prop :=
  ∃ (P : List Site) (v : Site) (j : Int),
    (∀ x ∈ P, Fire c A x ∧ r < projection X x ∧ projection X x ≤ M ∧
      r < projection Y x ∧ projection Y x ≤ M) ∧
    Pump (coneTable c X Y r) (fun z => z ∈ P) X j v P

variable {b : Field} {c : Signed} {A B T : Site → Prop} {x y z v X Y : Site}
    {r M L : Int}

theorem ConeShot.margin (h : ConeShot c A X Y r M) : r < M := by
  obtain ⟨_,_,_,good,pump⟩ := h
  obtain ⟨x,hx⟩ := pump.nonempty
  have := good x hx
  omega

theorem ConeShot.escape (h : ConeShot c A X Y r M)
    (stable : ∀ x, r < projection X x → r < projection Y x → c x ≤ 3)
    (avoid : ∀ x, T x → ¬ A x) (quota : ∀ x, T x → SQuota c T x) :
    CornerExit T X Y r M := by
  obtain ⟨P,v,j,good,pump⟩ := h
  let d := coneTable c X Y r
  let S := fun x => x ∈ P
  have safe (x : Site) : d x ≤ 3 := by
    unfold d coneTable
    split
    next hx => exact stable x hx.1 hx.2
    next => omega
  have seeds (x : Site) (hx : S x) : Fire c A x ∧ r < projection X x ∧ r < projection Y x :=
    ⟨(good x hx).1,(good x hx).2.1,(good x hx).2.2.2.1⟩
  have grow (x : Site) (hx : Fire d S x) : ¬ T x ∧ r < projection X x ∧ r < projection Y x := by
    let U (z : Site) := T z ∨ ¬ (r < projection X z ∧ r < projection Y z)
    have dis (z : Site) (hz : U z) (inP : S z) : False := by
      obtain ⟨fire,deep⟩ := seeds z inP
      exact fire T avoid (fun w h _ => quota w h) (hz.resolve_right (fun k => k deep))
    have cap (z : Site) (hz : U z) (_ : True) : SQuota d U z := by
      by_cases inside : r < projection X z ∧ r < projection Y z
      · rw [SQuota,show d z = c z from ite_eq_left inside]
        exact (quota z (hz.resolve_right (fun k => k inside))).mono (fun _ _ h => .inl h)
      have bound (y : Site) : off U y ≤ 1 := by unfold off; split <;> omega
      have := bound (E z)
      have := bound (W z)
      have := bound (N z)
      have := bound (Arena.S z)
      rw [SQuota,show d z = -1 from ite_eq_right inside]
      unfold incoming
      omega
    exact ⟨fun h => hx U dis cap (.inl h),
      Classical.byContradiction (fun h => hx U dis cap (.inr h))⟩
  have shot : Shoots d S X := ⟨j,v,P,pump⟩
  intro L
  obtain ⟨z,hz,far⟩ := shot.high L
  obtain ⟨x,hx,path⟩ := Grow.reaches hz S (fun _ h => h) (fun _ _ _ => safe _)
  have := good x hx
  exact ⟨x,z,path.mono grow,this.2.2.1,this.2.2.2.2,.inl far⟩

end Arena.Point
