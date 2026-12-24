import Arena.AltTraceMasks

/-! Any consistent prescription outside a finite box is represented
by some enumerated table. Values on classes confined to the box are
irrelevant to the continuation. -/
namespace Arena.Alt.Trace
open Arena.Point Arena.Slope Arena.Finite

variable {ns : List Site} {rs : Rays} {P Q D A : Nat} {base B : Region} {x y : Site}

theorem bit_tables (v : Field) (h : ∀ x, v x ≤ 1) (xs : List Site) :
    xs.map (fun x => (x,v x)) ∈ tables 1 xs := by
  induction xs with
  | nil => exact .head _
  | cons x xs ih =>
    change _ ∈ (tables 1 xs).flatMap (fun t =>
      (List.range (1+1)).map fun k => (x,k)::t)
    exact List.mem_flatMap.mpr ⟨_,ih,List.mem_map.mpr ⟨v x,List.mem_range.mpr
      (Nat.lt_succ_of_le (h x)),rfl⟩⟩

theorem bit_encode (hp : 0 < P) (hq : 0 < Q) (u : Uniform ns P Q D B) :
    ∃ t ∈ tables 1 (fortSquare (atlasBound ns P Q D)), ∀ x,
      decide (0 < atlasRead ns P Q D t x) = B x := by
  let v (x : Site) := (B x).toNat
  have av : Atlas ns P Q D v := u.map Bool.toNat
  let s := fortSquare (atlasBound ns P Q D)
  refine ⟨_,bit_tables v (by intro x; unfold v; cases B x <;> decide) s,?_⟩
  intro x
  obtain ⟨y,small,same⟩ := representative ns hp hq D x
  rw [atlasRead_complete av s ⟨y,(mem_fortSquare ..).mpr (by unfold radius at small; omega),same⟩]
  unfold v; cases B x <;> decide

def Consistent (ns : List Site) (P Q D : Nat) (B : Region) : Prop :=
  ∃ R : Nat, ∀ x y, R < radius x → R < radius y → Same ns P Q D x y → B x = B y

theorem Consistent.fill (h : Consistent ns P Q D B) :
    ∃ M, Uniform ns P Q D M ∧ Exterior (fun x => M x = B x) := by
  classical
  obtain ⟨R,ok⟩ := h
  let has (x : Site) := ∃ y, R < radius y ∧ Same ns P Q D x y ∧ B y = true
  let M (x : Site) := decide (has x)
  have f (x y : Site) (same : Same ns P Q D x y) (hy : has y) : has x := by
    obtain ⟨z,hz,e,bit⟩ := hy
    exact ⟨z,hz,same.trans e,bit⟩
  refine ⟨M,?_,R,?_⟩
  · intro x y same
    apply Bool.eq_iff_iff.mpr
    simp only [M,decide_eq_true_eq]
    exact ⟨f _ _ same.symm,f _ _ same⟩
  · intro x hx
    apply Bool.eq_iff_iff.mpr
    simp only [M,decide_eq_true_eq]
    exact ⟨fun ⟨y,hy,e,bit⟩ => (ok _ _ hx hy e).trans bit,
      fun bit => ⟨x,hx,Same.refl _ _ _ _ _,bit⟩⟩

theorem mask_exists (hp : 0 < P) (hq : 0 < Q)
    (match' : Consistent (names ns rs) (period P Q rs) (period P Q rs) (depth D A) B)
    (include' : Exterior (fun x => base x = true → B x = true))
    (restrict : Exterior (fun x => B x ≠ base x → ∃ r ∈ rs, Lane r.1 r.2 A x)) :
    ∃ t ∈ maskTables ns P Q D A rs,
      Exterior (fun x => mask ns P Q D A rs base t x = B x) := by
  obtain ⟨M,u,eq⟩ := match'.fill
  obtain ⟨t,mem,read⟩ := bit_encode (period_pos hp hq rs) (period_pos hp hq rs) u
  refine ⟨t,mem,((eq.both include').both restrict).imp ?_⟩
  rintro x ⟨⟨same,inc⟩,lim⟩
  unfold mask
  rw [read x,same]
  cases e : base x with
  | true => simp [inc e]
  | false =>
    by_cases active : B x = true
    · have h := lanes_iff.mpr (lim (by simp [active,e]))
      simp [active,h]
    · simp [Bool.eq_false_iff.mpr active]

end Arena.Alt.Trace
