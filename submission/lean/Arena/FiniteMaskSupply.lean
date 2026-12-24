import Arena.FiniteMaskRelax

/-! A supply can be truncated to the optional cells, the designated
cell, and one layer of neighbours. Outside the optional cells, every
quota except the designated one is deliberately inactive. -/

namespace Arena.Finite

open Point Alt

def supplyTable (c : Signed) (B : Region) (x : Site) : Signed :=
  fun y => if y = x ∨ B y ≠ true then c y else -1

def barred (A B E : Region) (P : List Site) : Region :=
  fun y => forbidden A B E y || decide (y ∈ P)

def target (x : Site) : Region := fun y => decide (y = x)

def supplyWidth (ms : List Site) (r : Nat) (x : Site) := r+radius x+atlasSize ms+1

def supplyDepth (D : Nat) (P : List Site) (x : Site) := D + atlasSize (x::P) + 1

def supplyTest (ns : List Site) (p q D : Nat) (c : Signed) (A B E : Region)
    (ms : List Site) (r : Nat) (P : List Site) (x : Site) : Bool :=
  maskRequestTest (Mask.basis ns ms) p q (supplyDepth D P x) (supplyTable c B x)
    (barred A B E P) (fun _ => false) (target x) ms (supplyWidth ms r x)

variable {ns ms P : List Site} {p q D r : Nat} {c : Signed}
  {A B E : Region} {x y z : Site} {T : Site → Prop}

theorem supplyTable_iff : SQuota (supplyTable c B x) T y ↔
    (y = x ∨ B y ≠ true → SQuota c T y) := by
  by_cases e : y = x ∨ B y ≠ true
  · simp only [SQuota,supplyTable,e,ite_true,true_implies]
  · exact ⟨fun _ h => False.elim (e h),fun _ => Exterior.trivial_quota
      (by simp only [supplyTable,ite_eq_right e,Int.le_refl]) T⟩

theorem barred_iff : barred A B E P y ≠ true ↔
    (A y ≠ true ∧ (B y = true ∨ E y = true)) ∧ y ∉ P := by
  rw [barred,Ne,Bool.or_eq_true,not_or,decide_eq_true_eq]
  exact and_congr forbidden_iff Iff.rfl

theorem supply_near (h : y = x ∨ Exceptions ms r y) (e : Adj y z) :
    Exceptions ms (supplyWidth ms r x) z := by
  have a := radius_adj e
  unfold supplyWidth
  rcases h with rfl|small|⟨n,hn,ne,near⟩
  · exact .inl (by omega)
  · exact .inl (by omega)
  · have := projection_step n e
    have := projection_step n e.symm
    have := atlasSize_le hn
    exact .inr ⟨n,hn,ne,by omega⟩

theorem supply_request (sub : ∀ y, E y = true → Exceptions ms r y) :
    Exterior.Supply c (asSet A) (asSet B) (asSet E) P x ↔
      MaskRequest (supplyTable c B x) (barred A B E P) (fun _ => false) (target x)
        ms (supplyWidth ms r x) := by
  constructor
  · rintro ⟨T,tx,⟨leg,R,far⟩,free,pay⟩
    let K := R + radius x + 1
    let U (y : Site) := T y ∧ radius y ≤ K ∧ Exceptions ms (supplyWidth ms r x) y
    have ux : U x := ⟨tx,by unfold K; omega,.inl (by unfold supplyWidth; omega)⟩
    refine ⟨U,⟨x,ux,by simp [target]⟩,?_,?_,K,?_⟩
    · intro y uy
      refine ⟨barred_iff.mpr ⟨leg _ uy.1,free _ uy.1⟩,supplyTable_iff.mpr ?_⟩
      intro why
      have inside : radius y < K ∧ (y = x ∨ Exceptions ms r y) := by
        rcases why with rfl|nb
        · exact ⟨by unfold K; omega,.inl rfl⟩
        · have e := (leg _ uy.1).2.resolve_left nb
          have low := Nat.le_of_not_gt (fun h => nb (far y h uy.1))
          exact ⟨by unfold K; omega,.inr (sub _ e)⟩
      apply (pay y uy.1 why).mono
      intro z e tz
      exact ⟨tz,Nat.le_trans (radius_adj e) inside.1,supply_near inside.2 e⟩
    · intro y outside
      exact ⟨fun uy => False.elim (outside uy.2.2),fun h => False.elim (Bool.false_ne_true h)⟩
    · intro y large
      exact ⟨fun uy => False.elim (Nat.not_le_of_lt large uy.2.1),
        fun h => False.elim (Bool.false_ne_true h)⟩
  · rintro ⟨T,⟨y,ty,tg⟩,ok,_,R,far⟩
    have atx : y = x := of_decide_eq_true tg
    subst y
    exact ⟨T,ty,⟨fun z tz => (barred_iff.mp (ok z tz).1).1,
      R,fun z hz tz => False.elim (Bool.false_ne_true ((far z hz).mp tz))⟩,
      fun z tz => (barred_iff.mp (ok z tz).1).2,fun z tz => supplyTable_iff.mp (ok z tz).2⟩

theorem same_member (s : Same (Mask.basis ns ms) p q (supplyDepth D P x) y z)
    (hx : y ∈ x::P) : y = z :=
  Mask.same_small s (by have := atlasSize_le hx; unfold supplyDepth; omega)

theorem target_uniform (ns ms : List Site) (p q D : Nat) (P : List Site) (x : Site) :
    Uniform (Mask.basis ns ms) p q (supplyDepth D P x) (target x) := by
  intro y z s
  apply Bool.eq_iff_iff.mpr
  simp only [target,decide_eq_true_eq]
  constructor
  · rintro rfl
    exact (same_member s (.head _)).symm
  · rintro rfl
    exact (same_member s.symm (.head _)).symm

theorem supplyTable_uniform (hc : Uniform ns p q D c) (hb : Uniform ns p q D B) :
    Uniform (Mask.basis ns ms) p q (supplyDepth D P x) (supplyTable c B x) := by
  intro y z s
  have old := s.weaken (ms:=ns) (d:=D) Mask.basis_left (by unfold supplyDepth; omega)
  have e := Bool.eq_iff_iff.mp (target_uniform ns ms p q D P x y z s)
  simp only [target,decide_eq_true_eq] at e
  simp only [supplyTable,e,hc _ _ old,hb _ _ old]

theorem barred_uniform (ha : Uniform ns p q D A)
    (hb : Uniform ns p q D B) (he : Uniform ns p q D E) :
    Uniform (Mask.basis ns ms) p q (supplyDepth D P x) (barred A B E P) := by
  intro y z s
  have old := s.weaken (ms:=ns) (d:=D) Mask.basis_left (by unfold supplyDepth; omega)
  have e : y ∈ P ↔ z ∈ P := by
    constructor
    · intro h
      rwa [← same_member s (.tail _ h)]
    · intro h
      rwa [← same_member s.symm (.tail _ h)]
  simp only [barred,e,forbidden_uniform ha hb he _ _ old]

theorem supplyTest_iff (hp : 0 < p) (hq : 0 < q)
    (hc : Uniform ns p q D c) (ha : Uniform ns p q D A)
    (hb : Uniform ns p q D B) (he : Uniform ns p q D E)
    (sub : ∀ y, E y = true → Exceptions ms r y) :
    supplyTest ns p q D c A B E ms r P x = true ↔
      Exterior.Supply c (asSet A) (asSet B) (asSet E) P x := by
  unfold supplyTest
  rw [maskRequestTest_iff hp hq (supplyTable_uniform hc hb) (barred_uniform ha hb he)
    (uniform_constant _ _ _ _ false) (target_uniform ns ms p q D P x)]
  exact (supply_request sub).symm

end Arena.Finite
