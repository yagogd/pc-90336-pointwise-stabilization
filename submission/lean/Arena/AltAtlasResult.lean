import Arena.AltAtlasCompact

/-! Positive certificates for a stable periodic background with any
finite list of deposits. A finite list of additional pins is allowed. -/
namespace Arena.Alt
open Arena.Point Arena.Slope

variable {b u v w : Field} {p q M R D : Nat} {S : List Site} {x y : Site}

theorem Congruent.period (cong : Congruent (p*q) x y) (per : Axial b p q) :
    ∃ z, Period b z ∧ y = shift x z := by
  obtain ⟨i,eq⟩ := cong
  refine ⟨times (p*q : Nat) i,?_,eq⟩
  have e : times (p*q : Nat) i = ((i.1*q)*p,(i.2*p)*q) := by
    simp only [times,Int.natCast_mul,Prod.ext_iff]
    grind
  rw [e]
  exact per.period _ _

theorem Same.eq_small (h : Same [(1,0),(0,1)] p q D x y) (hx : radius x < D) : x = y := by
  unfold radius at hx
  have a := h.2.2 (1,0) (by simp)
  have d := h.2.2 (0,1) (by simp)
  simp [projection] at a d
  exact Prod.ext (clip_small a (by omega)) (clip_small d (by omega))

theorem repaired_dip (hp : 0 < p) (hq : 0 < q) (per : Axial b p q) (dip : Dip b M R v)
    (low : DipMin b v M S w) (small : ∀ s ∈ S, radius s ≤ D) (u : Field) :
    Atlas [(1,0),(0,1)] (p*q) (p*q) (D+2*R+1)
      (fun x => min (u x + toll (p+q) 0) (w x)) := by
  intro x y same
  by_cases eq : x = y
  · rw [eq]
  have farx := low.far dip small (x := x) (by
    apply Nat.lt_of_not_ge
    intro e
    exact eq (same.eq_small (by omega)))
  have fary := low.far dip small (x := y) (by
    apply Nat.lt_of_not_ge
    intro e
    exact eq (same.symm.eq_small (by omega)).symm)
  have congr := Congruent.of_residues (Nat.mul_pos hp hq) same.1 same.2.1
  obtain ⟨z,pz,mz⟩ := congr.period per
  obtain ⟨t,pt,mt⟩ := congr.symm.period per
  have ew := Nat.le_antisymm (farx.compare low pz mz) (fary.compare low pt mt)
  have := farx.bound dip hp hq per
  dsimp only
  omega

theorem repair_free (hp : 0 < p) (hq : 0 < q) (per : Axial b p q)
    (hb : Stable b) (free : ¬∃ D, Controlled b D) : Repair b := by
  intro u hu S
  let C := toll (p+q) 0
  obtain ⟨A,hA⟩ := bound_list u S
  obtain ⟨D,hD⟩ := bound_list radius S
  obtain ⟨M,R,v,high,dip⟩ := dip_high free (A+C)
  obtain ⟨w,low⟩ := dip_minimum b v M S
  have up : Stabilizer b (fun x => u x+C) := by
    intro x
    have := hu x
    simp only [incoming] at *
    omega
  have pos := Nat.mul_pos hp hq
  refine ⟨_,_,_,_,C,_,pos,pos,repaired_dip hp hq per dip low hD u,
    stab_min up (low.stab hb dip.1),fun _ => Nat.min_le_left _ _,?_⟩
  intro x hx
  have := hA x hx
  exact Nat.min_eq_left (by rw [low.pin hx]; omega)

theorem repair_all (hp : 0 < p) (hq : 0 < q) (per : Axial b p q) (hb : Stable b) : Repair b := by
  by_cases ctl : ∃ D, Controlled b D
  · obtain ⟨_,h⟩ := ctl
    exact repair_controlled hp hq per hb h
  · exact repair_free hp hq per hb ctl

theorem atlas_for_list (hp : 0 < p) (hq : 0 < q) (per : Axial b p q) (hb : Stable b)
    (xs : List (Site × Nat)) (S : List Site) {u : Field} (hu : Stabilizer (deposit b xs) u) :
    ∃ (ns : List Site) (P Q D C : Nat) (v : Field), 0<P ∧ 0<Q ∧ Atlas ns P Q D v ∧
      Stabilizer (deposit b xs) v ∧ ∀ x ∈ S, v x = u x+C :=
  (repair_all hp hq per hb).list xs S hu

#print axioms repair_all
#print axioms atlas_for_list

end Arena.Alt
