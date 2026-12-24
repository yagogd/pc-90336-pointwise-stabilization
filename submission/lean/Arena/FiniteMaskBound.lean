import Arena.FiniteMaskSeed

/-! The second minimization keeps the required occupied site fixed.
On a maximal energy shell each shortening preserves every agreement
already obtained on that shell, and creates the requested new one.
The shell is finite, so this lowers the least possible support bound. -/

namespace Arena.Finite.Mask

open Point Alt Slope

def Settled (B : Region) (R : Nat) (T : Site → Prop) : Prop :=
  ∀ x, R < energy x → (T x ↔ B x = true)

variable {ns ms : List Site} {p q D r R : Nat} {s : Site}
  {c : Signed} {A B req : Region} {T : Site → Prop}

theorem Data.trimList (dat : Data ns p q D c A B)
    (pin : radius s ≤ seedBound ns ms p q D r)
    (big : bound ns ms p q D r < R) (h : Fit c A B ms r T)
    (hs : T s) (far : Settled B R T) (xs : List Site) :
    ∃ U, Fit c A B ms r U ∧ U s ∧ Settled B R U ∧
      ∀ x ∈ xs, R = energy x → (U x ↔ B x = true) := by
  induction xs with
  | nil => exact ⟨T,h,hs,far,by simp⟩
  | cons x xs ih =>
    obtain ⟨U,fit,us,settled,good⟩ := ih
    by_cases ok : R = energy x → (U x ↔ B x = true)
    · exact ⟨U,fit,us,settled,List.forall_mem_cons.mpr ⟨ok,good⟩⟩
    have eq : R = energy x := Classical.byContradiction (fun no => ok (fun e => False.elim (no e)))
    have exc : Exceptions ms r x := Classical.byContradiction (fun e => ok (fun _ => fit.fixed x e))
    let M := protect ns ms p q D r
    have low : enter ns ms D r ≤ M := by unfold M protect; omega
    have huge : horizon ns ms p q D r M < radius x := by
      apply Nat.lt_of_not_ge
      intro hx
      exact Nat.not_le_of_lt (eq ▸ big) (energy_le hx)
    obtain ⟨n,X,t,k,g,high,inside,_⟩ := dat.cut_at U low exc huge
    obtain ⟨V,hV,pull,keep⟩ := g.splice dat fit
    have save : ¬ Tube n X (width ns ms r) t s := by
      rintro ⟨_,top⟩
      have := Nat.le_trans (projection_size X s) (Nat.mul_le_mul g.axis.bx pin)
      unfold M protect at high
      omega
    have moved (y : Site) (hy : Tube n X (width ns ms r) t y) (le : R ≤ energy y) :
        V y ↔ B y = true := by
      rw [pull y hy,settled _ (Nat.lt_of_le_of_lt le (g.further hy)),g.transfer dat.hb hy]
    refine ⟨V,hV,(keep _ save).mpr us,?_,List.forall_mem_cons.mpr ⟨?_,?_⟩⟩
    · intro y large
      by_cases hy : Tube n X (width ns ms r) t y
      · exact moved _ hy (Nat.le_of_lt large)
      · exact (keep _ hy).trans (settled _ large)
    · exact fun _ => moved _ inside (Nat.le_of_eq eq)
    · intro y mem large
      by_cases hy : Tube n X (width ns ms r) t y
      · exact moved _ hy (Nat.le_of_eq large)
      · exact (keep _ hy).trans (good _ mem large)

theorem Data.trim (dat : Data ns p q D c A B)
    (pin : radius s ≤ seedBound ns ms p q D r) (h : Fit c A B ms r T) (hs : T s) :
    ∃ U, Fit c A B ms r U ∧ U s ∧ ∀ x, bound ns ms p q D r < radius x → (U x ↔ B x = true) := by
  let possible (R : Nat) := ∃ U, Fit c A B ms r U ∧ U s ∧ Settled B R U
  obtain ⟨R,far⟩ := h.far
  obtain ⟨K,⟨U,fit,us,settled⟩,least⟩ := min_at possible id R ⟨T,h,hs,far⟩
  suffices K ≤ bound ns ms p q D r from
    ⟨U,fit,us,fun x hx => settled x (Nat.lt_of_le_of_lt this
      (Nat.lt_of_lt_of_le hx (radius_energy x)))⟩
  apply Nat.le_of_not_gt
  intro big
  obtain ⟨V,hv,vs,done,shell⟩ := dat.trimList pin big fit us settled (fortSquare K)
  have st : Settled B (K-1) V := by
    intro x hx
    by_cases le : energy x ≤ K
    · have small := Nat.le_trans (radius_energy x) le
      exact shell _ ((mem_fortSquare ..).mpr (by unfold radius at small; omega)) (by omega)
    · exact done x (Nat.lt_of_not_ge le)
  have bad : K ≤ K-1 := least (K-1) ⟨V,hv,vs,st⟩
  omega

theorem Data.bounded (dat : Data ns p q D c A B) (hr : Uniform ns p q D req) :
    MaskRequest c A B req ms r ↔
      ∃ U, (∃ x, U x ∧ req x = true) ∧ (∀ x, U x → A x ≠ true ∧ SQuota c U x) ∧
        (∀ x, ¬ Exceptions ms r x → (U x ↔ B x = true)) ∧
        (∀ x, bound ns ms p q D r < radius x → (U x ↔ B x = true)) := by
  constructor
  · intro ex
    obtain ⟨T,s,h,hs,rs,pin⟩ := dat.seed hr ex
    obtain ⟨U,hu,us,far⟩ := dat.trim pin h hs
    exact ⟨U,⟨s,us,rs⟩,hu.localTest,hu.fixed,far⟩
  · rintro ⟨U,mark,good,fixed,far⟩
    exact ⟨U,mark,good,fixed,_,far⟩

#print axioms Data.bounded

end Arena.Finite.Mask
