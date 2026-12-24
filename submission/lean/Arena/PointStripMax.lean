import Arena.PointPlateau

/-!
A fort avoiding the tight pins cannot have bounded projection at all
positive-rate ends. No boundedness is required at a zero-rate end.
The proof cuts the raised field along physical collars.
-/
namespace Arena.Point

open Arena.Slope

variable {b c a : Field} {p q : Nat} {X Y z : Site} {xs : List (Site × Nat)}
    {H F g : Signed} {m R L n K : Int} {T A U : Site → Prop}

theorem no_lift_on (env : Finite.PinnedEnvelope b (Finite.sources xs) a H)
    (avoid : ∀ x, T x → ¬ saturated xs a H x) (quota : ∀ x, T x → SQuota (res b H) T x)
    (phys : Physical b g) (le : ∀ x, g x ≤ H x) (within : ∀ x, T x → U x)
    (bounded : ∃ K : Int, ∀ x, U x → H x ≤ K)
    (glue : ∀ x y, Adj x y → U x → ¬ U y → g y = H y) : ∀ z, ¬ T z := by
  classical
  let h (x : Site) := if U x then raise H T x else g x
  have above (x : Site) : g x ≤ h x := by
    unfold h
    split
    · have := le x
      have := flag_range T x
      unfold raise
      omega
    · omega
  have good : Good b h := by
    have hg := good_raise env.localize.good quota
    intro x
    by_cases inU : U x
    · apply (hg x).lift (ite_eq_left inU)
      intro y e
      by_cases inside : U y
      · exact Int.le_of_eq (ite_eq_left inside).symm
      rw [show h y = g y from ite_eq_right inside,glue x y e inU inside,raise,
        flag_zero (mt (within y) inside),Int.add_zero]
      exact Int.le_refl _
    exact (phys.1 x).lift (ite_eq_right inU) (fun y _ => above y)
  obtain ⟨B,hB⟩ := bounded
  obtain ⟨D,hD⟩ := phys.2
  have physical : Physical b h := by
    refine ⟨good,max (B+1) D,?_⟩
    intro x
    unfold h
    split
    next hx =>
      have := hB x hx
      have := flag_range T x
      unfold raise
      omega
    next => have := hD x; omega
  have pin : Finite.Capped (Finite.sources xs) a h := by
    intro x hx
    have := env.ceiling x hx
    unfold h
    split
    · by_cases hit : T x
      · have : H x ≠ a x := fun eq => avoid x hit ⟨hx,eq⟩
        rw [raise,flag_one hit]
        omega
      rw [raise,flag_zero hit]
      omega
    · have := le x; omega
  intro z hz
  have below := env.major _ physical pin z
  rw [show h z = raise H T z from ite_eq_left (within z hz),raise,flag_one hz] at below
  omega

theorem SideInfo.collar (s : SideInfo b p q X Y H)
    (plate : Plateau b Y s.F H m L) (bound : 0 < s.a → Capped T Y) :
    ∃ (R : Int) (g : Signed), Physical b g ∧ (∀ x, g x ≤ H x) ∧
      (∀ x, T x → 0 < s.a → projection Y x ≤ R) ∧
      (∀ x y, Adj x y → projection Y x ≤ R → R < projection Y y → g y = H y) ∧
      ∃ B : Int, ∀ x, 0 ≤ projection Y x → (0 < s.a → projection Y x ≤ R) → H x ≤ B := by
  have choose : ∃ R : Int, ∀ x, T x → 0 < s.a → projection Y x ≤ R := by
    by_cases pos : 0 < s.a
    · obtain ⟨R,hR⟩ := bound pos
      exact ⟨R,fun x hx _ => hR x hx⟩
    exact ⟨0,fun _ _ h => False.elim (pos h)⟩
  obtain ⟨R,hR⟩ := choose
  let N := max L R
  obtain ⟨g,phys,le,glue⟩ := plate.slabs (N + radius Y)
  obtain ⟨B,hB⟩ := s.bounded N
  obtain ⟨C,hC⟩ := s.high
  refine ⟨N,g,phys,le,fun x hx pos => Int.le_trans (hR x hx pos) (Int.le_max_right ..),?_,
    B+C,?_⟩
  · intro x y e hx hy
    exact glue y (by unfold N at hy; omega) (by have := projection_step Y e; omega)
  · intro x hx hx'
    have := hB x hx'
    have := hC x hx
    omega

theorem no_capped_fort (env : Finite.PinnedEnvelope b (Finite.sources xs) a H)
    (s : SideInfo b p q X Y H) (t : SideInfo b p q X (neg Y) H)
    (one : Plateau b Y s.F H m L) (two : Plateau b (neg Y) t.F H n K)
    (avoid : ∀ x, T x → ¬ saturated xs a H x) (quota : ∀ x, T x → SQuota (res b H) T x)
    (above : 0 < s.a → Capped T Y) (below : 0 < t.a → Capped T (neg Y)) :
    ∀ z, ¬ T z := by
  obtain ⟨R,g,pg,le,hi,first,B,hB⟩ := s.collar one above
  obtain ⟨S,h,ph,le',lo,last,C,hC⟩ := t.collar two below
  let U (x : Site) := (0 < s.a → projection Y x ≤ R) ∧ (0 < t.a → projection (neg Y) x ≤ S)
  apply no_lift_on (U:=U) env avoid quota (pg.join ph)
    (fun x => Int.max_le.mpr ⟨le x,le' x⟩) (fun x hx => ⟨hi x hx,lo x hx⟩)
  · refine ⟨max B C,?_⟩
    intro x hx
    by_cases pos : 0 ≤ projection Y x
    · exact Int.le_trans (hB x pos hx.1) (Int.le_max_left ..)
    exact Int.le_trans (hC x (by rw [projection_neg]; omega) hx.2) (Int.le_max_right ..)
  · intro x y edge hx hy
    by_cases high : 0 < s.a → projection Y y ≤ R
    · have bad : ¬ (0 < t.a → projection (neg Y) y ≤ S) := fun h => hy ⟨high,h⟩
      have pos : 0 < t.a := Classical.byContradiction (fun h => bad (fun e => False.elim (h e)))
      have eq := last x y edge (hx.2 pos) (Int.lt_of_not_ge (fun e => bad (fun _ => e)))
      rw [eq,Int.max_eq_right (le y)]
    · have pos : 0 < s.a := Classical.byContradiction (fun h => high (fun e => False.elim (h e)))
      have eq := first x y edge (hx.1 pos) (Int.lt_of_not_ge (fun e => high (fun _ => e)))
      rw [eq,Int.max_eq_left (le' y)]

end Arena.Point
