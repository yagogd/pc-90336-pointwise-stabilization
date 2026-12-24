import Arena.FiniteMaskBound

/-! Effective search over finite mask perturbations. The checks include
points arbitrarily far outside the chosen support box, using the exact
signature lemma. They also include a prescribed required bit. -/

namespace Arena.Finite

open Point Alt

namespace Mask

def exceptionsTest (ms : List Site) (r : Nat) : Region :=
  fun x => decide (radius x ≤ r) ||
    ms.any fun n => decide (n ≠ O ∧ (projection n x).natAbs ≤ r)

def paint (B : Region) (R : Nat) (ys : List Site) : Region :=
  fun x => if radius x ≤ R then decide (x ∈ ys) else B x

def misses (U : Region) : Field := fun x => bif U x then 0 else 1

def checks (c : Signed) (A B : Region) (ms : List Site) (r : Nat) (U : Region) : Region :=
  fun x => decide (U x = true → A x ≠ true ∧ c x + (incoming (misses U) x : Int) ≤ 3) &&
    (exceptionsTest ms r x || decide (U x = B x))

def watch (D r R : Nat) := D+r+R+1

def trial (ns : List Site) (p q D : Nat) (c : Signed) (A B req : Region)
    (ms : List Site) (r R : Nat) (ys : List Site) : Bool :=
  let U := paint B R ys
  let d := watch D r R
  let v := basis ns ms
  (fortSquare (atlasBound v p q d)).any (fun x => U x && req x) &&
    atlasAll v p q (d + atlasSize v) (checks c A B ms r U)

variable {ns ms ys : List Site} {p q D r R : Nat} {x : Site}
  {c : Signed} {A B req U : Region}

theorem exceptionsTest_iff : exceptionsTest ms r x = true ↔ Exceptions ms r x := by
  simp only [exceptionsTest,Exceptions,Bool.or_eq_true,List.any_eq_true,decide_eq_true_eq]

theorem paint_fixed (B : Region) (R : Nat) (ys : List Site) {x : Site} (hx : R < radius x) :
    paint B R ys x = B x := ite_eq_right (Nat.not_le_of_lt hx)

theorem paint_uniform (hb : Uniform ns p q D B) (ms : List Site) (r R : Nat) (ys : List Site) :
    Uniform (basis ns ms) p q (watch D r R) (paint B R ys) := by
  intro x y he
  have far : R < watch D r R := by unfold watch; omega
  by_cases small : radius x ≤ R
  · rw [same_small he (Nat.lt_of_le_of_lt small far)]
  · have other := mt (same_disk he far).mpr small
    rw [paint_fixed _ _ _ (Nat.lt_of_not_ge small),paint_fixed _ _ _ (Nat.lt_of_not_ge other)]
    exact hb x y (he.weaken basis_left (by unfold watch; omega))

theorem misses_off (U : Region) : misses U = off (fun x => U x = true) := by
  funext x
  cases h : U x <;> simp [misses,off,h]

theorem checks_iff : checks c A B ms r U x = true ↔
    (U x = true → A x ≠ true ∧ SQuota c (fun y => U y = true) x) ∧
    (¬ Exceptions ms r x → (U x = true ↔ B x = true)) := by
  simp only [checks,Bool.and_eq_true,Bool.or_eq_true,exceptionsTest_iff,decide_eq_true_eq,
    SQuota,misses_off]
  rw [← Bool.eq_iff_iff (a:=U x) (b:=B x)]
  by_cases ex : Exceptions ms r x <;> simp [ex]

theorem checks_uniform (dat : Data ns p q D c A B)
    (hu : Uniform (basis ns ms) p q (watch D r R) U) :
    Uniform (basis ns ms) p q (watch D r R + atlasSize (basis ns ms)) (checks c A B ms r U) := by
  intro x y he
  have old := he.weaken (ms:=ns) (d:=D) basis_left (by unfold watch; omega)
  have short := he.weaken (ms:=basis ns ms) (d:=watch D r R) (List.Subset.refl _)
    (Nat.le_add_right _ _)
  have test : exceptionsTest ms r x = exceptionsTest ms r y := by
    apply Bool.eq_iff_iff.mpr
    rw [exceptionsTest_iff,exceptionsTest_iff]
    exact same_exceptions he (by unfold watch; omega)
  have offA : Atlas (basis ns ms) p q (watch D r R) (misses U) := hu.map
    (fun b => bif b then 0 else 1)
  simp only [checks,hu _ _ short,dat.ha _ _ old,dat.hb _ _ old,dat.hc _ _ old,
    he.incomes dat.hp dat.hq offA,test]

theorem trial_iff (dat : Data ns p q D c A B) (hr : Uniform ns p q D req) :
    trial ns p q D c A B req ms r R ys = true ↔
      let U := paint B R ys
      (∃ x, U x = true ∧ req x = true) ∧
      (∀ x, U x = true → A x ≠ true ∧ SQuota c (fun y => U y = true) x) ∧
      (∀ x, ¬ Exceptions ms r x → (U x = true ↔ B x = true)) := by
  let v := basis ns ms
  let d := watch D r R
  let U := paint B R ys
  have hu := paint_uniform dat.hb ms r R ys
  have mark : (∃ x ∈ fortSquare (atlasBound v p q d), U x = true ∧ req x = true) ↔
      ∃ x, U x = true ∧ req x = true := by
    constructor
    · exact fun ⟨x,_,h⟩ => ⟨x,h⟩
    · rintro ⟨x,hx,re⟩
      obtain ⟨y,small,same⟩ := representative v dat.hp dat.hq d x
      have u : U x = U y := hu _ _ same
      have a := hr _ _ (same.weaken basis_left (by unfold d watch; omega))
      exact ⟨y,(mem_fortSquare ..).mpr (by unfold radius at small; omega),u.symm.trans hx,
        a.symm.trans re⟩
  simp only [trial,Bool.and_eq_true,List.any_eq_true,
    uniform_test (checks_uniform dat hu) dat.hp dat.hq,checks_iff,forall_and]
  exact and_congr mark Iff.rfl

end Mask

def maskRequestTest (ns : List Site) (p q D : Nat) (c : Signed) (A B req : Region)
    (ms : List Site) (r : Nat) : Bool :=
  let R := Mask.bound ns ms p q D r
  (Mask.masks (fortSquare R)).any (Mask.trial ns p q D c A B req ms r R)

def maskChangeTest (ns : List Site) (p q D : Nat) (c : Signed) (A B : Region)
    (ms : List Site) (r : Nat) : Bool :=
  maskRequestTest ns p q D c A B (fun _ => true) ms r

variable {ns ms : List Site} {p q D r : Nat} {c : Signed} {A B req : Region}

theorem maskRequestTest_iff (hp : 0 < p) (hq : 0 < q) (hc : Uniform ns p q D c)
    (ha : Uniform ns p q D A) (hb : Uniform ns p q D B) (hr : Uniform ns p q D req) :
    maskRequestTest ns p q D c A B req ms r = true ↔ MaskRequest c A B req ms r := by
  have dat : Mask.Data ns p q D c A B := ⟨hp,hq,hc,ha,hb⟩
  let R := Mask.bound ns ms p q D r
  simp only [maskRequestTest,List.any_eq_true,Mask.trial_iff dat hr]
  constructor
  · rintro ⟨ys,_,mark,good,fixed⟩
    refine ⟨fun x => Mask.paint B R ys x = true,mark,good,fixed,R,fun x hx => ?_⟩
    change Mask.paint B R ys x = true ↔ _
    rw [Mask.paint_fixed _ _ _ hx]
  · intro yes
    obtain ⟨U,mark,good,fixed,far⟩ := (dat.bounded hr).mp yes
    obtain ⟨ys,mem,eq⟩ := Mask.masks_full U (fortSquare R)
    have agree (x : Site) : (Mask.paint B R ys x = true) ↔ U x := by
      by_cases small : radius x ≤ R
      · rw [Mask.paint,ite_eq_left small,decide_eq_true_eq]
        exact (eq x ((mem_fortSquare ..).mpr (by unfold radius at small; omega))).symm
      · rw [Mask.paint_fixed _ _ _ (Nat.lt_of_not_ge small)]
        exact (far _ (Nat.lt_of_not_ge small)).symm
    have e : (fun x => Mask.paint B R ys x = true) = U := funext (fun x => propext (agree x))
    refine ⟨ys,mem,?_,?_,?_⟩
    · obtain ⟨x,hx,h⟩ := mark
      exact ⟨x,(agree x).mpr hx,h⟩
    · intro x hx
      have g := good x ((agree x).mp hx)
      exact ⟨g.1,by rw [show (fun y => Mask.paint B (Mask.bound ns ms p q D r) ys y = true) = U from e]; exact g.2⟩
    · exact fun x hx => (agree x).trans (fixed x hx)

theorem maskChangeTest_iff (hp : 0 < p) (hq : 0 < q) (hc : Uniform ns p q D c)
    (ha : Uniform ns p q D A) (hb : Uniform ns p q D B) :
    maskChangeTest ns p q D c A B ms r = true ↔ MaskChange c A B ms r :=
  (maskRequestTest_iff hp hq hc ha hb (uniform_constant ns p q D true)).trans
    (maskRequest_all ..)

#print axioms maskRequestTest_iff

end Arena.Finite
