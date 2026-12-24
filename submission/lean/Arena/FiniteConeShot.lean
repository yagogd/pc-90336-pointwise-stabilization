import Arena.FiniteShoot
import Arena.PointConeShot

/-! A finite angular escape certificate. The signed value outside the
cone is kept when checking the infinite propagation condition. -/

namespace Arena.Finite

open Point

abbrev ConeShotCode := Nat × ShootCode

def insideCorner (X Y : Site) (r M : Int) (P : List Site) : Bool :=
  P.all fun x => decide (r < projection X x ∧ projection X x ≤ M ∧
    r < projection Y x ∧ projection Y x ≤ M)

def coneShotTest (ns : List Site) (p q D : Nat) (c : Signed) (A : Region)
    (X Y : Site) (r M : Int) (w : ConeShotCode) : Bool :=
  let P := w.2.2.2.1
  fireAll c A P w.1 && insideCorner X Y r M P &&
    shootTest (X::Y::ns) p q (D+r.natAbs+1) (coneTable c X Y r)
      (fun x => decide (x ∈ P)) X w.2

variable {ns : List Site} {p q D : Nat} {c : Signed} {A : Region} {X Y : Site} {r M : Int}

theorem Uniform.corner (hc : Uniform ns p q D c) (X Y : Site) (r : Int) :
    Uniform (X::Y::ns) p q (D+r.natAbs+1) (coneTable c X Y r) := by
  intro x y he
  have hx := (uniform_clip (r:=r) he (.head _) (by omega)).2
  have hy := (uniform_clip (r:=r) he (.tail _ (.head _)) (by omega)).2
  have hx' : r < projection X x ↔ r < projection X y := by omega
  have hy' : r < projection Y x ↔ r < projection Y y := by omega
  have eq := hc _ _ (he.weaken (fun _ h => .tail _ (.tail _ h)) (by omega))
  simp only [coneTable,hx',hy',eq]

theorem coneShotTest_iff (hp : 0 < p) (hq : 0 < q) (hc : Uniform ns p q D c) :
    ConeShot c (fun x => A x = true) X Y r M ↔
      ∃ w, coneShotTest ns p q D c A X Y r M w = true := by
  have pump (P : List Site) (v : Site) (j : Int) :
      Pump (coneTable c X Y r) (fun x => x ∈ P) X j v P ↔
      ∃ s t, shootTest (X::Y::ns) p q (D+r.natAbs+1) (coneTable c X Y r)
        (fun x => decide (x ∈ P)) X (j,v,P,s,t) = true := by
    have seed : (fun x => x ∈ P) = (fun x => decide (x ∈ P) = true) := by
      funext x; simp
    rw [seed]
    simp only [shootTest,Bool.and_eq_true,periodTest_iff hp hq (hc.corner X Y r)]
    constructor
    · intro h
      obtain ⟨s,t,run⟩ := (pumpTest_iff h.period).mp h
      exact ⟨s,t,h.period,run⟩
    · rintro ⟨s,t,per,run⟩
      exact (pumpTest_iff per).mpr ⟨s,t,run⟩
  constructor
  · rintro ⟨P,v,j,start,go⟩
    obtain ⟨k,hk⟩ := (fireAll_iff c A P).mp (fun x hx => (start x hx).1)
    obtain ⟨s,t,hst⟩ := (pump P v j).mp go
    refine ⟨(k,j,v,P,s,t),?_⟩
    simp only [coneShotTest,Bool.and_eq_true,insideCorner,List.all_eq_true,decide_eq_true_eq]
    exact ⟨⟨hk,fun x hx => (start x hx).2⟩,hst⟩
  · rintro ⟨⟨k,j,v,P,s,t⟩,yes⟩
    simp only [coneShotTest,Bool.and_eq_true,insideCorner,List.all_eq_true,decide_eq_true_eq] at yes
    exact ⟨P,v,j,fun x hx => ⟨(fireAll_iff _ _ _).mpr ⟨k,yes.1.1⟩ x hx,yes.1.2 x hx⟩,
      (pump P v j).mpr ⟨s,t,yes.2⟩⟩

end Arena.Finite
