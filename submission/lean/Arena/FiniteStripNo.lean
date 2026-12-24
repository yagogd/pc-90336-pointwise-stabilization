import Arena.FinitePinsTest

/-! A rejection of a specified list of heights. The two outward
certificates can have different periods and different run lengths.
The orientation and order of escape are part of the certificate. -/

namespace Arena.Finite

open Slope Point

abbrev LastStripCode := Nat × Site × Site × List Site × List Site × StripTimes
abbrev ReadyCode := (Site × Site) × (Nat × Nat × Nat) × (EndCode × EndCode) ×
  (ShootCode × ShootCode) × LastStripCode
abbrev StripNoCode := List Site × Nat × ShapeCode × ReadyCode

def lastStripTest (ns : List Site) (P Q D : Nat) (c : Signed) (A : Region)
    (X Y : Site) (N : Nat) (w : LastStripCode) : Bool :=
  stripTest ns P Q D c A X Y N w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2.1 w.2.2.2.2.2

def extraSeeds (A : Region) (Y : Site) (N : Nat) : Region :=
  fun x => A x || decide ((N:Int) < projection Y x)

def readyTest (ns : List Site) (P Q D : Nat) (c : Signed) (V : List Site)
    (xs : List (Site × Nat)) (a : Field) (h : Signed) (w : ReadyCode) : Bool :=
  let X := w.1.1
  let Y := w.1.2
  let p := w.2.1.1
  let q := w.2.1.2.1
  let r := w.2.1.2.2
  let A := saturatedRead xs a h
  let N := stripCap p q r Y
  decide (0 < p ∧ 0 < q ∧ determinant X Y ≠ 0) &&
    (saturationInside xs a h Y r &&
    (endTest ns P Q D c V X Y p q r w.2.2.1.1 &&
    (endTest ns P Q D c V X (neg Y) p q r w.2.2.1.2 &&
    (shootTest ns P Q D c A Y w.2.2.2.1.1 &&
    (shootTest ns P Q D c (extraSeeds A Y N) (neg Y) w.2.2.2.1.2 &&
    lastStripTest ns P Q D c A X Y N w.2.2.2.2)))))

def stripReject (b : Field) (p q : Nat) (xs : List (Site × Nat)) (a : Field)
    (w : StripNoCode) : Bool :=
  let V := w.1
  let k := w.2.1
  let t := w.2.2.1
  let h := shapeRead V k t
  decide (0 < k) && (clampTest xs a h && (!(starTest b xs a h) &&
    readyTest (shapeN V t) (shapeP p k t) (shapeQ q k t) (shapeD V t)
      (res b h) V xs a h w.2.2.2))

variable {ns V : List Site} {p q P Q D N : Nat} {b a : Field} {A : Region} {X Y : Site}
  {xs : List (Site × Nat)} {h c : Signed}

theorem lastStripTest_iff (hp : 0 < P) (hq : 0 < Q) (hc : Uniform ns P Q D c) :
    (∃ R v w U W, CoverStrip c (fun x => A x = true) X Y N R v w U W) ↔
      ∃ w, lastStripTest ns P Q D c A X Y N w = true := by
  constructor
  · rintro ⟨R,v,w,U,W,cov⟩
    obtain ⟨T,ht⟩ := (stripTest_iff hp hq hc).mp cov
    exact ⟨(R,v,w,U,W,T),ht⟩
  · rintro ⟨⟨R,v,w,U,W,T⟩,ht⟩
    exact ⟨R,v,w,U,W,(stripTest_iff hp hq hc).mpr ⟨T,ht⟩⟩

theorem extraSeeds_eq : (fun x => extraSeeds A Y N x = true) =
    (fun x => A x = true ∨ (N:Int) < projection Y x) := by
  funext x
  exact propext (by simp only [extraSeeds,Bool.or_eq_true,decide_eq_true_eq])

theorem readyTest_iff (hP : 0 < P) (hQ : 0 < Q) (hc : Uniform ns P Q D c) :
    StripReady c (saturated xs a h) V ↔
      ∃ w, readyTest ns P Q D c V xs a h w = true := by
  have aeq := saturatedRead_eq (xs:=xs) (a:=a) (h:=h)
  have first (Y : Site) :
      Shoots c (saturated xs a h) Y ↔
        ∃ w, shootTest ns P Q D c (saturatedRead xs a h) Y w = true := by
    rw [← shootTest_iff hP hQ hc,aeq]
  have second (Y : Site) (M : Nat) :
      Shoots c (fun x => saturated xs a h x ∨ (M:Int) < projection Y x) (neg Y) ↔
        ∃ w, shootTest ns P Q D c (extraSeeds (saturatedRead xs a h) Y M) (neg Y) w = true := by
    rw [← shootTest_iff hP hQ hc,extraSeeds_eq]
    simp only [saturatedRead,saturated,decide_eq_true_eq]
  have last (X Y : Site) (M : Nat) :
      (∃ R v w U W, CoverStrip c (saturated xs a h) X Y M R v w U W) ↔
        ∃ w, lastStripTest ns P Q D c (saturatedRead xs a h) X Y M w = true := by
    rw [← lastStripTest_iff hP hQ hc,aeq]
  constructor
  · rintro ⟨X,Y,p,q,r,b₁,b₂,hp,hq,det,ins,le,ri,sh,sj,fin⟩
    obtain ⟨e,he⟩ := (endTest_iff hP hQ hc hp hq).mp ⟨b₁,le⟩
    obtain ⟨f,hf⟩ := (endTest_iff hP hQ hc hp hq).mp ⟨b₂,ri⟩
    obtain ⟨i,hi⟩ := (first Y).mp sh
    obtain ⟨j,hj⟩ := (second Y _).mp sj
    obtain ⟨k,hk⟩ := (last X Y _).mp fin
    refine ⟨((X,Y),(p,q,r),(e,f),(i,j),k),?_⟩
    simp only [readyTest,Bool.and_eq_true,decide_eq_true_eq,saturationInside_iff]
    exact ⟨⟨hp,hq,det⟩,ins,he,hf,hi,hj,hk⟩
  · rintro ⟨⟨⟨X,Y⟩,⟨p,q,r⟩,⟨e,f⟩,⟨i,j⟩,k⟩,yes⟩
    simp only [readyTest,Bool.and_eq_true,decide_eq_true_eq,saturationInside_iff] at yes
    obtain ⟨⟨hp,hq,det⟩,ins,he,hf,hi,hj,hk⟩ := yes
    obtain ⟨b₁,le⟩ := (endTest_iff hP hQ hc hp hq).mpr ⟨e,he⟩
    obtain ⟨b₂,ri⟩ := (endTest_iff hP hQ hc hp hq).mpr ⟨f,hf⟩
    exact ⟨X,Y,p,q,r,b₁,b₂,hp,hq,det,ins,le,ri,(first Y).mpr ⟨i,hi⟩,
      (second Y _).mpr ⟨j,hj⟩,(last X Y _).mpr ⟨k,hk⟩⟩

theorem stripReject_iff (hp : 0 < p) (hq : 0 < q) (per : Axial b p q) :
    StripNo b xs a ↔ ∃ w, stripReject b p q xs a w = true := by
  constructor
  · rintro ⟨V,k,h,shape,cap,bad,strip⟩
    obtain ⟨t,rfl⟩ := shape.encode
    obtain ⟨_,_,_,_,hk,_⟩ := shape
    obtain ⟨w,yes⟩ := (readyTest_iff (shapeP_pos hp hk t) (shapeQ_pos hq hk t)
      (shapeRead_uniform hp hq hk per V t)).mp strip
    refine ⟨(V,k,t,w),?_⟩
    simp only [stripReject,Bool.and_eq_true,decide_eq_true_eq,clampTest_iff,not_test,starTest_iff]
    exact ⟨hk,cap,bad,yes⟩
  · rintro ⟨⟨V,k,t,w⟩,yes⟩
    simp only [stripReject,Bool.and_eq_true,decide_eq_true_eq,clampTest_iff,not_test,starTest_iff] at yes
    obtain ⟨hk,cap,bad,wit⟩ := yes
    exact ⟨V,k,_,shapeRead_shape V hk t,cap,bad,
      (readyTest_iff (shapeP_pos hp hk t) (shapeQ_pos hq hk t)
        (shapeRead_uniform hp hq hk per V t)).mpr ⟨w,wit⟩⟩

end Arena.Finite
