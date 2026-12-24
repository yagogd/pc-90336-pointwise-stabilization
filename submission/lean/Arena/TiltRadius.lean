import Arena.TiltSmall
import Arena.AltRadius

/-! A computable radius for the linked increments. In dimension two
the only approximation input is the finite integer argument in AltRadius.
For collinear sets the double-plane exclusion suffices. -/
namespace Arena.Slope

variable {b : Field} {p q D : Nat} {s t x y v w a z i e : Site} {d : Signed}

def boxRadius (p q : Nat) := Alt.Radius.bound (radial p q) (span p q) + smallBox p q
def budgetRadius (p q : Nat) := 2*boxRadius p q

theorem HasArea.data (h : HasArea b p q) (u : Setting b p q D d) :
    Alt.Radius.Data (Linked b p q) (Shares b p q) (radial p q) (span p q) where
  hL := radial_pos u.hp u.hq
  hC := by have := u.hp; unfold span; omega
  avoid := fun hx hz ne ha hb le hc eq => u.no_combo ne (hx.under u) (hz.under u) ha hb hc le eq
  basis := h.basis u
  cross := by
    intro x t hx pos
    obtain ⟨l,v,w,pl,vl,mv,mw,lo,hi⟩ := hx.cross (t:=t) u.hp u.hq (by rw [dot_symm]; exact pos)
    exact ⟨w,v,⟨l,pl,vl,mw,mv⟩,by rw [dot_symm]; exact hi,by rw [dot_symm]; exact lo⟩
  diameter := fun sh => sh.diameter u.hp u.hq
  slide := fun sh => sh.slide
  enter := fun lx sh => sh.enter u h lx

theorem Linked.within (lv : Linked b p q v) (u : Setting b p q D d) : Within v (boxRadius p q) := by
  by_cases a : HasArea b p q
  · exact ((a.data u).within lv).mono (by unfold boxRadius; omega)
  by_cases n : v = O
  · simp [n,O,Within]
  obtain ⟨w,nw,lw,sh⟩ := lv.first n
  have box : Within w (span p q) := by simpa [vec,O] using sh.diameter u.hp u.hq
  have det : determinant w v = 0 := Classical.byContradiction (fun h => a ⟨w,v,lw,lv,h⟩)
  exact (lv.line_box u nw det box).mono (by unfold boxRadius smallBox; omega)

theorem Linked.radius_bound (lv : Linked b p q v) (u : Setting b p q D d) :
    radius v ≤ budgetRadius p q := by
  obtain ⟨a,c⟩ := lv.within u
  unfold radius budgetRadius; omega

theorem linked_list (u : Setting b p q D d) :
    ∃ V : List Site, (∀ v, v ∈ V ↔ Linked b p q v) ∧ O ∈ V ∧
      ∀ v ∈ V, radius v ≤ budgetRadius p q := by
  obtain ⟨V,hV⟩ := Linked.finite u
  exact ⟨V,hV,(hV O).mpr .start,fun v mv => ((hV v).mp mv).radius_bound u⟩

end Arena.Slope
