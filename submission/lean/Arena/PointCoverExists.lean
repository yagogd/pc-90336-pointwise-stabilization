import Arena.PointCoverStrip

/-!
The strip test is complete for tables with two eventually periodic ends.
No common period of the ends is needed. The periodicity condition is on
the strip itself, without assumptions on the extensions to the plane.
-/
namespace Arena.Point

open Arena.Slope

variable {c : Signed} {A T : Site → Prop} {x y z v w X Y : Site}
variable {p q N R : Nat} {P Q : List Site}

def EndShift (c : Signed) (X Y : Site) (N : Nat) : Prop :=
  ∃ (R : Int) (v : Site), 0 < projection X v ∧ projection Y v = 0 ∧
    ∀ x, (projection Y x).natAbs ≤ N → R ≤ projection X x → c x ≤ c (shift x v)

theorem section_list (T : Site → Prop) (B : Nat) (bounded : ∀ x, T x → radius x ≤ B) :
    ∃ P : List Site, ∀ x, x ∈ P ↔ T x := by
  classical
  refine ⟨(fortSquare B).filter (fun x => decide (T x)),?_⟩
  intro x
  simp only [List.mem_filter,decide_eq_true_eq,and_iff_right_iff_imp]
  exact fun h => radius_mem (bounded x h)

theorem sweeps_exists (det : determinant X Y ≠ 0)
    (all : ∀ x, Fire (clamped c Y N) A x) (no : ∀ x, R ≤ projection X x → ¬ A x)
    (pos : 0 < projection X v) (null : projection Y v = 0)
    (per : ∀ x, (projection Y x).natAbs ≤ N → R ≤ projection X x → c x ≤ c (shift x v)) :
    ∃ P, Sweeps c A X Y N R v P := by
  let T (x : Site) := (projection Y x).natAbs ≤ N ∧
    R ≤ projection X x ∧ projection X x ≤ R + projection X v + radius X
  let K := N + R + (projection X v).natAbs + radius X
  have bd (x : Site) (hx : T x) : radius x ≤ (radius X + radius Y)*K := by
    apply NearBox.radius_bound det
    unfold NearBox K
    unfold T at hx
    omega
  obtain ⟨P,hP⟩ := section_list T _ bd
  refine ⟨P,⟨⟨pos,?_,fun x _ => all x,?_,?_⟩,null,?_⟩⟩
  · intro x high
    simp only [clamped,projection_shift Y x v,null,Int.add_zero]
    split
    · exact per x (by assumption) high
    · exact Int.le_refl _
  · intro x hx D avoid quota hit
    have old := (hP x).mp hx
    let H (z : Site) := D z ∧ R ≤ projection X z
    apply all (shift x v) H (fun z hz => no z hz.2) _ ⟨hit,?_⟩
    · intro z hz _
      have good := quota z hz.1 hz.2
      have inside := clamped_inside good
      have low : (R:Int) + radius X < projection X z := by
        apply Int.lt_of_not_ge
        intro back
        exact avoid z hz.1 ((hP z).mpr ⟨inside,hz.2,by omega⟩)
      apply good.mono
      intro y e hy
      exact ⟨hy,by have := projection_step X e.symm; omega⟩
    · rw [projection_shift]
      have := old.2.1
      omega
  · let m := (R:Int) / projection X v + 1
    have h := Int.emod_add_mul_ediv R (projection X v)
    have := Int.emod_nonneg R (Int.ne_of_gt pos)
    have := Int.emod_lt_of_pos R pos
    refine ⟨times m v,(hP _).mpr ?_⟩
    unfold T
    rw [projection_times,projection_times,null,Int.mul_zero,
      show m * projection X v = projection X v * ((R:Int) / projection X v) + projection X v by
        rw [show m = _ from rfl,Int.add_mul,Int.one_mul,Int.mul_comm _ (projection X v)]]
    omega
  · exact fun x hx lo up => (hP _).mpr ⟨hx,lo,by omega⟩

theorem coverStrip_exists (det : determinant X Y ≠ 0)
    (seeds : ∃ K : Int, ∀ x, A x → (projection X x).natAbs ≤ K)
    (right : EndShift c X Y N) (left : EndShift c (neg X) Y N)
    (empty : ∀ T : Site → Prop, (∀ x, T x → ¬ A x) → (∀ x, T x → SQuota c T x) →
      (∀ x, T x → (projection Y x).natAbs ≤ N) → ∀ x, ¬ T x) :
    ∃ R v w P Q, CoverStrip c A X Y N R v w P Q := by
  have all (x : Site) : Fire (clamped c Y N) A x := by
    intro T avoid quota
    have inside (x : Site) (hx : T x) := clamped_inside (quota x hx trivial)
    apply empty T avoid _ inside
    intro z hz
    have := quota _ hz trivial
    rwa [SQuota,clamped,ite_eq_left (inside _ hz)] at this
  obtain ⟨K,seeds⟩ := seeds
  obtain ⟨a,v,fwd,fy,fr⟩ := right
  obtain ⟨d,w,back,by',bk⟩ := left
  let R := K.natAbs + a.natAbs + d.natAbs + 1
  obtain ⟨P,p⟩ := sweeps_exists (R:=R) det all
    (fun x hi ax => by have := seeds x ax; dsimp [R] at hi; omega) fwd fy
    (fun x hx hi => fr x hx (by dsimp [R] at hi; omega))
  obtain ⟨Q,q⟩ := sweeps_exists (R:=R) (neg_swap det) all
    (fun x hi ax => by have := seeds x ax; rw [projection_neg] at hi; dsimp [R] at hi; omega)
    back by' (fun x hx hi => bk x hx (by dsimp [R] at hi; omega))
  exact ⟨R,v,w,P,Q,det,p,q,fun x _ _ => all x⟩

end Arena.Point
