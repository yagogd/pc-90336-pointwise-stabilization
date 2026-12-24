import Arena.TiltLink

/-! Transfer between period indices and physical sites and the resulting
ray exclusion. All bounds below are consequences of the stated hypotheses. -/
namespace Arena.Slope

variable {b : Field} {p q D r : Nat} {s t x y v w a : Site}
  {F H d : Signed} {l : Template} {k c : Int}

theorem split_site (hp : 0 < p) (hq : 0 < q) (x : Site) :
    shift (repOf p q x) (lattice p q (cell p q x)) = x := move_rep hp hq _

theorem cell_error (hp : 0 < p) (hq : 0 < q) (x : Site) :
    radius (vec x (lattice p q (cell p q x))) ≤ p+q := by
  let z := lattice p q (cell p q x)
  let r := repOf p q x
  have eq : shift r z = x := split_site hp hq x
  have spec : radius r ≤ p+q := rep_radius hp hq x
  change radius (vec x z) ≤ p+q
  rw [← eq]
  simp only [radius,vec,shift] at spec ⊢
  omega

theorem Setting.drift (u : Setting b p q D d) (x : Site) :
    d (lattice p q (cell p q x)) ≤ d x + (D*(p+q) : Nat) :=
  Int.le_trans ((u.cap.local.slope u.grad).close x _)
    (Int.add_le_add_left (Int.ofNat_le.mpr (Nat.mul_le_mul_left D (cell_error u.hp u.hq x))) _)

theorem physical_as_index (p q : Nat) (a i : Site) :
    dot a (lattice p q i) = dot (fullSlope p q a) i := by
  simp only [lattice,dot,fullSlope]; grind

theorem Setting.no_plane (u : Setting b p q D d) (ha : a ≠ O) :
    ¬Under d p q (times 2 (fullSlope p q a)) 1 := by
  intro hi
  obtain ⟨t,strip⟩ := strip_exists u.hp u.hq u.per ha
  apply exclude_twice u.stable u.cap u.grad strip
    (2*(radius a * (p+q) : Nat)+(D*(p+q) : Nat) : Int)
  intro x
  have eq := congrArg (dot a) (split_site u.hp u.hq x)
  rw [dot_shift,physical_as_index] at eq
  have h := hi (cell p q x)
  rw [dot_left] at h
  have := dot_bound a (repOf p q x) (rep_radius u.hp u.hq x)
  have := u.drift x
  omega

theorem radial_pos (hp : 0 < p) (hq : 0 < q) : 0 < radial p q :=
  Nat.mul_pos (Nat.mul_pos (by decide) hp) hq

theorem Setting.no_ray (u : Setting b p q D d) (hv : v ≠ O) :
    ¬Under d p q (times (radial p q) v) 1 := by
  have ne : liftSlope p q v ≠ O := by
    intro e
    have a := congrArg Prod.fst e
    have c := congrArg Prod.snd e
    simp only [liftSlope,O] at a c
    have h1 := (Int.mul_eq_zero.mp a).resolve_right (by have := u.hq; omega)
    have h2 := (Int.mul_eq_zero.mp c).resolve_right (by have := u.hp; omega)
    exact hv (Prod.ext h1 h2)
  have eq : times (radial p q) v = times 2 (fullSlope p q (liftSlope p q v)) := by
    simp only [radial,Int.natCast_mul,show ((2:Nat):Int) = 2 from rfl,times,fullSlope,liftSlope]
    grind
  rw [eq]; exact u.no_plane ne

theorem Setting.no_combo (u : Setting b p q D d) (hv : v ≠ O)
    (x' : Under d p q x 1) (y' : Under d p q y 1)
    {A B C : Int} (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 < C) (le : A+B ≤ C)
    (eq : shift (times A x) (times B y) = times C (times (radial p q) v)) : False := by
  have h := (x'.scale ha).add (y'.scale hb)
  rw [eq,Int.mul_one,Int.mul_one] at h
  exact u.no_ray hv (Under.cancel (h.weaken u (show A+B ≤ C*1 by omega)) hc)

theorem Accessible.box (h : Accessible b p q v) (g : GradientBound b D) :
    Within v (D*(p+q)) := by
  obtain ⟨f,af,lf⟩ := h
  have bound (i : Site) (r : radius (lattice p q i) ≤ p+q) :
      dot v i ≤ (D*(p+q) : Nat) := by
    have hh := (lf.slope g).origin (lattice p q i)
    rw [af.at_lattice] at hh
    have := Nat.mul_le_mul_left D r
    omega
  have a := bound (1,0) (by simp [radius,lattice])
  have c := bound (-1,0) (by simp [radius,lattice])
  have e := bound (0,1) (by simp [radius,lattice])
  have s := bound (0,-1) (by simp [radius,lattice])
  simp only [dot,Int.mul_neg,Int.mul_one,Int.mul_zero] at a c e s
  unfold Within; omega

theorem Linked.finite (u : Setting b p q D d) :
    ∃ V : List Site, ∀ v, v ∈ V ↔ Linked b p q v := by
  classical
  let r := D*(p+q)
  let xs := (List.range (2*r+1)).map fun i : Nat => (i:Int)-r
  let ys := xs.flatMap fun i => xs.map fun j => (i,j)
  have mem (x : Int) (h : x.natAbs ≤ r) : x ∈ xs :=
    List.mem_map.mpr ⟨(x+r).toNat,List.mem_range.mpr (by omega),by omega⟩
  refine ⟨ys.filter (fun v => decide (Linked b p q v)),fun v => ?_⟩
  simp only [List.mem_filter,decide_eq_true_eq,and_iff_right_iff_imp]
  intro hv
  obtain ⟨a,c⟩ := (hv.accessible u.stable).box u.grad
  exact List.mem_flatMap.mpr ⟨_,mem _ a,List.mem_map.mpr ⟨_,mem _ c,rfl⟩⟩

end Arena.Slope
