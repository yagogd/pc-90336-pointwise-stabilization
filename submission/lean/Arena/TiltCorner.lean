import Arena.TiltSimple

/-! A polygon corner uses either two unrestricted axes or exactly one
axis at an attained cylindrical end rate. An origin corner uses the
recurrent normalization and the full polar cone. -/
namespace Arena.Slope
open Arena.Point

variable {b : Field} {f g : Face} {V : List Site} {hi : Bool} {v X : Site}
  {p q D L R : Nat} {d G : Signed}

theorem block_second (u : Setting b f.p f.q D d) (plane : HasPlane V)
    (mem : LinkedList b f.p f.q V) (h : Vertex V f g v hi) (af : Affine f.p f.q v G) :
    ¬TotalOffer (res b G) f.p f.q (faceAxis f hi) (faceAxis g (!hi)) true := by
  have ug : Setting b g.p g.q D d := by rw [h.grid.1,h.grid.2]; exact u
  have mg : LinkedList b g.p g.q V := by rw [h.grid.1,h.grid.2]; exact mem
  have ag : Affine g.p g.q v G := by rw [h.grid.1,h.grid.2]; exact af
  have no := block_dual ug plane mg h.second h.rim' h.tangent' ag
  rwa [h.grid.1,h.grid.2] at no

theorem single_corner (u : Setting b f.p f.q D d) (plane : HasPlane V)
    (mem : LinkedList b f.p f.q V) (h : Vertex V f g v hi) (ne : v ≠ O)
    (sg : Single b f hi) : Alt.pairOK b f g v hi = true := by
  have pos : 0 < g.m := by
    have := g.nonneg
    apply Int.lt_of_not_ge
    intro e
    have det : determinant f.t g.t ≠ 0 := by
      intro z
      have a := h.angle
      rw [z,Int.mul_zero] at a
      omega
    apply ne
    apply dot_pair_injective det
    · rw [h.rim.1,sg.zero,dot_symm O,dot_zero]
    · rw [h.rim'.1,dot_symm O,dot_zero]; omega
  apply h.pair_of_simple u mem ne sg.zero sg.pos sg.top (Alt.Face.doubleTest_positive _ _ pos)
  · exact fun _ ha => block_simple u plane mem h.first h.rim h.tangent sg ha.1
  · exact fun _ ha => block_second u plane mem h ha.1

theorem corner_complete (u : Setting b f.p f.q D d) (plane : HasPlane V)
    (mem : LinkedList b f.p f.q V) (h : Vertex V f g v hi) :
    Alt.pairOK b f g v hi = true := by
  by_cases ne : v = O
  · exact h.pair_of_zero u mem ne
  have ug : Setting b g.p g.q D d := by rw [h.grid.1,h.grid.2]; exact u
  have mg : LinkedList b g.p g.q V := by rw [h.grid.1,h.grid.2]; exact mem
  rcases axis_complete u plane mem h.first h.rim ne with ok|sg
  · rcases axis_complete ug plane mg h.second h.rim' ne with ok'|sg'
    · apply h.pair_of_double u mem ne ok ok'
      · exact fun _ ha => block_dual u plane mem h.first h.rim h.tangent ha.1
      · exact fun _ ha => block_second u plane mem h ha.1
    · exact h.pair_swap u.per (single_corner ug plane mg h.swap ne sg')
  · exact single_corner u plane mem h ne sg

theorem Setting.polygon (u : Setting b p q D d) (area : HasArea b p q) :
    Alt.polygonOK b p q (budgetRadius p q) = true := by
  obtain ⟨V,mem,zero,bd⟩ := linked_list u
  obtain ⟨v,w,lv,lw,det⟩ := area
  have pl : HasPlane V := ⟨zero,v,(mem _).mpr lv,w,(mem _).mpr lw,det⟩
  apply polygonScan_iff.mpr
  refine ⟨V,pl,bd,?_,?_⟩
  · intro f grid _ fa
    exact face_complete (D:=D) (d:=d) (by rw [grid.1,grid.2]; exact u) pl
      (by rw [grid.1,grid.2]; exact mem) fa _
  · intro f g v hi grid _ _ h
    exact corner_complete (D:=D) (d:=d) (by rw [grid.1,grid.2]; exact u) pl
      (by rw [grid.1,grid.2]; exact mem) h

end Arena.Slope
