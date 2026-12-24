import Arena.PointStripCert
import Arena.FiniteStrip
import Arena.FiniteVertex

/-! Exact local checks at all pins, and two independent certificates
for the ends of a band. The two periodic tables need not be the same.
Signed residuals are checked on all of each indicated half-plane. -/

namespace Arena.Finite

open Slope Point

variable {b a : Field} {xs : List (Site × Nat)} {h c : Signed}
  {p q P Q D r : Nat} {ns V : List Site} {X Y : Site}

def clampTest (xs : List (Site × Nat)) (a : Field) (h : Signed) : Bool :=
  (sources xs).all fun x => decide (h x ≤ a x)

def starTest (b : Field) (xs : List (Site × Nat)) (a : Field) (h : Signed) : Bool :=
  (sources xs).all fun x => decide (h x = (a x:Int) ∧ res (deposit b xs) h x ≤ 3)

def saturatedRead (xs : List (Site × Nat)) (a : Field) (h : Signed) : Region :=
  fun x => decide (x ∈ sources xs ∧ h x = (a x:Int))

def saturationInside (xs : List (Site × Nat)) (a : Field) (h : Signed)
    (Y : Site) (r : Nat) : Bool :=
  (sources xs).all fun x => decide (h x = (a x:Int) → (projection Y x).natAbs ≤ r)

theorem clampTest_iff : clampTest xs a h = true ↔ Capped (sources xs) a h := by
  simp only [clampTest,Capped,List.all_eq_true,decide_eq_true_eq]

theorem starTest_iff : starTest b xs a h = true ↔ SourcePass b xs a h := by
  have eq (x : Site) : res (deposit b xs) h x ≤ 3 ↔ At (deposit b xs) h x := by
    unfold res At
    omega
  simp only [starTest,SourcePass,List.all_eq_true,decide_eq_true_eq,eq]

theorem saturatedRead_eq :
    (fun x => saturatedRead xs a h x = true) = saturated xs a h := by
  funext x
  exact propext (by simp only [saturatedRead,saturated,decide_eq_true_eq])

theorem saturationInside_iff :
    saturationInside xs a h Y r = true ↔
      ∀ x, saturated xs a h x → (projection Y x).natAbs ≤ r := by
  simp only [saturationInside,saturated,List.all_eq_true,decide_eq_true_eq,and_imp]

def stableTest (b : Field) (p q : Nat) : Bool :=
  (residuesBox p q).all fun x => decide (b x ≤ 3)

theorem stableTest_iff (hp : 0 < p) (hq : 0 < q) (per : Axial b p q) :
    stableTest b p q = true ↔ Stable b := by
  simp only [stableTest,List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro test x
    rw [← per.reduce hp hq x]
    exact test _ (repOf_mem hp hq x)
  · exact fun hb x _ => hb x

def tailEqTest (ns : List Site) (P Q D : Nat) (c : Signed)
    (Y : Site) (r p q : Nat) (b : Field) : Bool :=
  atlasAll (Y::ns) (P*p) (Q*q) (D+r+1) fun x =>
    decide ((r:Int) ≤ projection Y x → c x = (b x:Int))

theorem tailEqTest_iff (hP : 0 < P) (hQ : 0 < Q) (hc : Uniform ns P Q D c)
    (hp : 0 < p) (hq : 0 < q) (per : Axial b p q) :
    tailEqTest ns P Q D c Y r p q b = true ↔ ∀ x, (r:Int) ≤ projection Y x → c x = (b x:Int) := by
  have pp := Nat.mul_pos hP hp
  have qq := Nat.mul_pos hQ hq
  have inv : Uniform (Y::ns) (P*p) (Q*q) (D+r+1)
      (fun x => decide ((r:Int) ≤ projection Y x → c x = (b x:Int))) := by
    intro x y same
    have sub : ns ⊆ Y::ns := fun _ h => .tail _ h
    have e := (uniform_clip (r:=(r:Int)) same (List.mem_cons_self (a:=Y)) (by omega)).1
    have d := (hc.period pp qq (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _)) x y
      (same.weaken sub (by omega))
    have f := (same.divide pp qq (Nat.dvd_mul_left _ _) (Nat.dvd_mul_left _ _)).background hp hq per
    simp only [e,d,f]
  unfold tailEqTest
  rw [uniform_test inv pp qq]
  simp only [decide_eq_true_eq]

abbrev EndCode := List (Site × Nat) × Nat

def endField (p q : Nat) (t : List (Site × Nat)) := atlasRead [] p q 0 t

theorem endField_axial (p q : Nat) (t : List (Site × Nat)) :
    Axial (endField p q t) p q := by
  intro x i j
  apply atlasRead_atlas
  simp [Alt.Same,residue,Int.add_mul_emod_self_right]

def endGeometry (b : Field) (V : List Site) (X Y : Site) (p q a : Nat) : Bool :=
  sidePolarTest b p q Y ||
    (decide (0 < a ∧ times a Y ∈ V) &&
      (!(offerTest b p q X Y false) && !(offerTest b p q (neg X) Y false)))

def endTest (ns : List Site) (P Q D : Nat) (c : Signed)
    (V : List Site) (X Y : Site) (p q r : Nat) (w : EndCode) : Bool :=
  let b := endField p q w.1
  stableTest b p q && tailEqTest ns P Q D c Y r p q b && endGeometry b V X Y p q w.2

theorem endGeometry_iff (hp : 0 < p) (hq : 0 < q) (per : Axial b p q) (hb : Stable b) :
    (∃ i, endGeometry b V X Y p q i = true) ↔
      SidePolar b Y ∨ ((∃ i : Nat, 0 < i ∧ times i Y ∈ V) ∧
        (¬ ReverseOffer b p q X Y false) ∧ (¬ ReverseOffer b p q (neg X) Y false)) := by
  simp only [endGeometry,Bool.or_eq_true,Bool.and_eq_true,not_test,decide_eq_true_eq,
    sidePolarTest_iff per hb hp hq,offerTest_iff per hp hq]
  constructor
  · rintro ⟨i,hi | ⟨hi,hj⟩⟩
    · exact .inl hi
    · exact .inr ⟨⟨i,hi⟩,hj⟩
  · rintro (hi|⟨⟨i,hi⟩,hj⟩)
    · exact ⟨0,.inl hi⟩
    · exact ⟨i,.inr ⟨hi,hj⟩⟩

theorem endTest_iff (hP : 0 < P) (hQ : 0 < Q) (hc : Uniform ns P Q D c)
    (hp : 0 < p) (hq : 0 < q) :
    (∃ b, EndTest c V X Y p q r b) ↔ ∃ w, endTest ns P Q D c V X Y p q r w = true := by
  constructor
  · rintro ⟨b,hb⟩
    have h : Alt.Atlas [] p q 0 b := uniform_periodic hb.per hp hq [] 0
    obtain ⟨t,eq⟩ := h.to_table hp hq
    obtain ⟨i,hi⟩ := (endGeometry_iff hp hq hb.per hb.stable).mpr hb.check
    refine ⟨(t,i),?_⟩
    simp only [endTest,endField,← eq,Bool.and_eq_true,stableTest_iff hp hq hb.per,
      tailEqTest_iff hP hQ hc hp hq hb.per]
    exact ⟨⟨hb.stable,hb.tail⟩,hi⟩
  · rintro ⟨⟨t,i⟩,yes⟩
    have per := endField_axial p q t
    simp only [endTest,Bool.and_eq_true,stableTest_iff hp hq per,
      tailEqTest_iff hP hQ hc hp hq per] at yes
    exact ⟨_,yes.1.1,per,yes.1.2,(endGeometry_iff hp hq per yes.1.1).mp ⟨i,yes.2⟩⟩

end Arena.Finite
