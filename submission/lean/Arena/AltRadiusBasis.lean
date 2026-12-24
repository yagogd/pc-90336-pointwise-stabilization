import Arena.AltRadiusCore

/-! A pair of independent bounded points supplies a third vertex with
a quantitative separation from any long base. -/
namespace Arena.Alt.Radius
open Arena.Slope

variable {A : Site → Prop} {Pair : Site → Site → Prop} {L C H : Nat}
  {x u v : Site}

private theorem determinant_bound (x : Site) (bu : Within u H) (bv : Within v H)
    (ne : determinant u v ≠ 0) :
    x.1.natAbs ≤ H*(determinant x u).natAbs + H*(determinant x v).natAbs := by
  have id : x.1*determinant u v = u.1*determinant x v-v.1*determinant x u := by
    simp only [determinant]; grind
  have big : x.1.natAbs ≤ (x.1*determinant u v).natAbs := by
    rw [Int.natAbs_mul]
    have := Nat.mul_le_mul_left x.1.natAbs (by omega : 1 ≤ (determinant u v).natAbs)
    simpa using this
  have h : (u.1*determinant x v).natAbs ≤ H*(determinant x v).natAbs := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul_right _ bu.1
  have k : (v.1*determinant x u).natAbs ≤ H*(determinant x u).natAbs := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul_right _ bv.1
  rw [id] at big
  omega

private theorem pick_wide (g : Data A Pair L C) (x : Site) :
    ∃ z, A z ∧ Within z (L*C+C) ∧
      x.1.natAbs ≤ 2*((L*C+C)*(determinant x z).natAbs) := by
  obtain ⟨u,v,hu,hv,bu,bv,ne⟩ := g.basis
  have := determinant_bound x bu bv ne
  by_cases h : (L*C+C)*(determinant x u).natAbs ≤ (L*C+C)*(determinant x v).natAbs
  · exact ⟨v,hv,bv,by omega⟩
  exact ⟨u,hu,bu,by omega⟩

theorem Data.wide (g : Data A Pair L C) (hx : 0 < x.1) :
    ∃ z s, A z ∧ Within z (L*C+C) ∧ (s = 1 ∨ s = -1) ∧ 0 < s*determinant x z ∧
      x.1 ≤ (2*((L*C+C:Nat):Int))*(s*determinant x z) := by
  obtain ⟨z,hz,bz,wide⟩ := pick_wide g x
  have ne : determinant x z ≠ 0 := by
    intro e
    simp [e] at wide
    omega
  have ex : ∃ s : Int, (s = 1 ∨ s = -1) ∧ s*determinant x z = ↑(determinant x z).natAbs := by
    by_cases h : 0 < determinant x z
    · exact ⟨1,Or.inl rfl,by omega⟩
    exact ⟨-1,Or.inr rfl,by omega⟩
  obtain ⟨s,hs,eq⟩ := ex
  refine ⟨z,s,hz,bz,hs,by omega,?_⟩
  rw [eq,Int.mul_assoc,←Int.natCast_mul]
  omega

end Arena.Alt.Radius
