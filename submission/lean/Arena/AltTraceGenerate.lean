import Arena.AltTraceSample
import Arena.AltTraceTable

/-! Any physical discrepancy with primitive ray traces and prescribed
support in the lanes agrees at infinity with an enumerated mask. -/
namespace Arena.Alt.Trace
open Arena.Point Arena.Slope Arena.Finite

def RaySpec (b : Field) (f : Signed) (V : List Site) (X Y : Site) : Prop :=
  Period b X ∧ Cyl X f ∧ determinant X Y ≠ 0 ∧ projection Y X = 0 ∧ Null V X

def AdmissibleRays (b : Field) (f : Signed) (V : List Site) (rs : Rays) : Prop :=
  ∀ r ∈ rs, RaySpec b f V r.1 r.2

def added (H : Signed) (base : Region) (h : Signed) : Region :=
  fun x => base x || decide (H x < h x)

def Restricted (H : Signed) (base : Region) (h : Signed) (A : Nat) (rs : Rays) : Prop :=
  Exterior (fun x => marked H base x < h x → ∃ r ∈ rs, Lane r.1 r.2 A x)

variable {ns V : List Site} {rs : Rays} {P Q D A L k M : Nat}
    {base B : Region} {X Y x y : Site} {r : Site × Site}
    {H F f h G : Signed} {b : Field}

theorem cyl_agree (det : determinant X Y ≠ 0) (orth : projection Y X = 0)
    (cy : Cyl (times k X) G) (pos : 0 < k) (d : k*(projection X X).natAbs ∣ M)
    (same : Congruent M x y) (eq : projection Y x = projection Y y) :
    G x = G y := by
  have one (x y : Site) (cc : Congruent M x y) (e : projection Y x = projection Y y)
      (le : projection X x ≤ projection X y) : G x = G y := by
    obtain ⟨j,rfl⟩ := cc.step d pos (det_nz det) (det_swap det) orth e le
    rw [show times (j*k : Nat) X = times j (times k X) by
      simp only [times,Int.natCast_mul,Int.mul_assoc],cy.multiple]
  rcases Int.le_total (projection X x) (projection X y) with l|l
  · exact one x y same eq l
  · exact (one y x same.symm eq.symm l).symm

theorem OnBands.lane (ag : OnBands h G X Y) (det : determinant X Y ≠ 0) (A : Nat) :
    Exterior (fun x => Lane X Y A x → h x = G x) := by
  obtain ⟨T,eq⟩ := ag A
  exact (wide det A T).imp (by
    rintro x far ⟨lo,hi⟩
    exact eq x lo (by have := far lo; omega))

theorem lane_constant (hp : 0 < P) (hq : 0 < Q) (s : ShapeData ns V P Q D L H)
    (u : Uniform ns P Q D base) (tails : Tails b f h) (A : Nat)
    (spec : RaySpec b f V r.1 r.2) (mem : r ∈ rs) :
    ∃ R : Nat, ∀ x y, R < radius x → R < radius y →
      Same (names ns rs) (period P Q rs) (period P Q rs) (depth D A) x y →
      Lane r.1 r.2 A x → added H base h x = added H base h y := by
  obtain ⟨X,Y⟩ := r
  change RaySpec b f V X Y at spec
  obtain ⟨per,cf,det,orth,zero⟩ := spec
  obtain ⟨G,_,cy,ag⟩ := tails X Y per cf det orth
  have pos := Nat.mul_pos hp hq
  have tab : Uniform ns (P*Q) (P*Q) D (fun x => H x - plane V L x) :=
    Uniform.period s pos pos (Nat.dvd_mul_right _ _) (Nat.dvd_mul_left _ _)
  have he := sample_bands pos tab zero det orth
  have hc := sample_cyl pos tab zero
  have d := period_ray mem (det_nz det) P Q
  obtain ⟨R,far⟩ := (he.lane det A).both (ag.lane det A)
  refine ⟨R,?_⟩
  intro x y hx hy same lx
  have ly := (same_lane mem same).mp lx
  have con := Congruent.of_residues (period_pos hp hq rs) same.1 same.2.1
  have row : projection Y x = projection Y y := clip_small (same.2.2 _ (name_snd mem ns))
    (by have : (projection Y x).natAbs ≤ A := lx.1; unfold depth; omega)
  have ex := far x hx
  have ey := far y hy
  have c : Cyl (times (P*Q : Nat) X) G := cy.multiple _
  unfold added
  rw [profile_base hp hq u A rs x y same,ex.1 lx,ex.2 lx,ey.1 ly,ey.2 ly,
    cyl_agree det orth hc pos d con row,cyl_agree det orth c pos d con row]

theorem added_le (one : ∀ x, h x ≤ H x+1) (base : Region) (x : Site) :
    marked H (added H base h) x = max (marked H base x) (h x) := by
  have := one x
  unfold marked added
  cases e : base x <;> by_cases gt : H x < h x <;> simp [gt] <;> omega

theorem enumerate (hp : 0 < P) (hq : 0 < Q) (s : ShapeData ns V P Q D L H)
    (u : Uniform ns P Q D base) (tails : Tails b f h) (spec : AdmissibleRays b f V rs)
    (one : ∀ x, h x ≤ H x+1) (lim : Restricted H base h A rs) :
    ∃ t ∈ maskTables ns P Q D A rs, Exterior (fun x =>
      marked H (mask ns P Q D A rs base t) x = max (marked H base x) (h x)) := by
  let C := added H base h
  have far : Exterior (fun x => C x ≠ base x → ∃ r ∈ rs, Lane r.1 r.2 A x) := by
    apply Exterior.imp lim
    intro x hx ne
    apply hx
    by_cases bx : base x = true
    · exact False.elim (ne (by simp [C,added,bx]))
    have high : H x < h x := by
      apply Int.lt_of_not_ge
      intro low; exact ne (by simp [C,added,Int.not_lt_of_ge low])
    simpa [marked,Bool.eq_false_iff.mpr bx] using high
  have consistent : Consistent (names ns rs) (period P Q rs) (period P Q rs) (depth D A) C := by
    let Test (r : Site × Site) (R : Nat) := ∀ x y, R < radius x → R < radius y →
      Same (names ns rs) (period P Q rs) (period P Q rs) (depth D A) x y →
      Lane r.1 r.2 A x → C x = C y
    have test (r : Site × Site) : ∃ T : Nat, ∀ R ≥ T, r ∈ rs → Test r R := by
      by_cases m : r ∈ rs
      · obtain ⟨N,ok⟩ := lane_constant hp hq s u tails A (spec r m) m
        exact ⟨N,fun _ le _ x y hx hy => ok x y (by omega) (by omega)⟩
      · exact ⟨0,fun _ _ e => False.elim (m e)⟩
    obtain ⟨T,ok⟩ := Slope.finite_sync (fun r R => r ∈ rs → Test r R) test rs
    obtain ⟨R,out⟩ := far
    refine ⟨T+R,?_⟩
    intro x y hx hy same
    by_cases l : C x = base x
    · by_cases d : C y = base y
      · exact l.trans ((profile_base hp hq u A rs x y same).trans d.symm)
      obtain ⟨r,m,ly⟩ := out y (by omega) d
      exact (ok (T+R) (by omega) r m m y x hy hx same.symm ly).symm
    obtain ⟨r,m,lx⟩ := out x (by omega) l
    exact ok (T+R) (by omega) r m m x y hx hy same lx
  obtain ⟨t,mem,eq⟩ := mask_exists hp hq consistent
    (base:=base) ⟨0,fun x _ hx => by simp [C,added,hx]⟩ far
  refine ⟨t,mem,eq.imp ?_⟩
  intro x hx
  unfold marked
  rw [hx]
  exact added_le one base x

#print axioms enumerate
end Arena.Alt.Trace
