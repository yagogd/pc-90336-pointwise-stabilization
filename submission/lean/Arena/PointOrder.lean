import Arena.PointFacet

/-! Finite extrema of integral pairings and oriented ratios. -/
namespace Arena.Point

open Arena.Slope

variable {V : List Site} {f g : Face} {p q R : Nat} {hi : Bool}
    {x y u v w t s : Site} {k : Int}

theorem list_peak (V : List Site) (P : Site → Prop) (F : Signed)
    (exists' : ∃ v ∈ V, P v) :
    ∃ v ∈ V, P v ∧ ∀ w ∈ V, P w → F w ≤ F v := by
  obtain ⟨x,hx,px⟩ := exists'
  obtain ⟨B,hB⟩ := bound_list (fun x => (F x).natAbs) V
  obtain ⟨v,hv,best⟩ := intMax (fun y => y ∈ V ∧ P y) F x ⟨hx,px⟩ B
    (fun y hy => by have := hB _ hy.1; omega)
  exact ⟨v,hv.1,hv.2,fun w hw pw => best _ ⟨hw,pw⟩⟩

theorem HasPlane.best (plane : HasPlane V) (t s : Site) :
    ∃ v, MaxAt V v t ∧ ∀ w ∈ V, dot w t = dot v t → dot w s ≤ dot v s := by
  obtain ⟨x,hx,_,best⟩ := list_peak V (fun _ => True) (fun u => dot u t)
    ⟨O,plane.1,trivial⟩
  obtain ⟨v,hv,eq,lead⟩ := list_peak V (fun u => dot u t = dot x t)
    (fun u => dot u s) ⟨x,hx,rfl⟩
  exact ⟨v,⟨hv,fun w hw => by rw [eq]; exact best w hw trivial⟩,
    fun w hw e => lead w hw (e.trans eq)⟩

theorem HasPlane.strict (plane : HasPlane V) (top : MaxAt V v t) (ne : t ≠ O) :
    ∃ w ∈ V, dot w t < dot v t := by
  apply Classical.byContradiction
  intro no
  have tied (w : Site) (hw : w ∈ V) : dot w t = dot v t :=
    Int.le_antisymm (top.2 w hw) (Int.le_of_not_gt (fun e => no ⟨w,hw,e⟩))
  obtain ⟨a,ha,d,hd,indep⟩ := plane.2
  have zero := tied _ plane.1
  rw [dot_symm O,dot_zero] at zero
  apply ne
  apply dot_pair_injective indep
  · rw [dot_symm t,dot_symm O,dot_zero,tied _ ha,← zero]
  · rw [dot_symm t,dot_symm O,dot_zero,tied _ hd,← zero]

private theorem ratio_trans {a b c d e g : Int} (ha : 0 < a) (hc : 0 < c) (he : 0 < e)
    (one : b*c ≤ d*a) (two : d*e ≤ g*c) : b*e ≤ g*a := by
  apply Int.le_of_mul_le_mul_left _ hc
  calc
    _ = (b*c)*e := by grind
    _ ≤ (d*a)*e := Int.mul_le_mul_of_nonneg_right one (Int.le_of_lt he)
    _ = a*(d*e) := by grind
    _ ≤ a*(g*c) := Int.mul_le_mul_of_nonneg_left two (Int.le_of_lt ha)
    _ = _ := by grind

theorem least_ratio (L : List Site) (A B : Signed)
    (ex : ∃ x ∈ L, 0 < A x) :
    ∃ x ∈ L, 0 < A x ∧ ∀ y ∈ L, 0 < A y → B x * A y ≤ B y * A x := by
  induction L with
  | nil => simp at ex
  | cons u L ih =>
    by_cases tail : ∃ x ∈ L, 0 < A x
    · obtain ⟨x,hx,pos,least⟩ := ih tail
      by_cases good : 0 < A u ∧ B u * A x ≤ B x * A u
      · refine ⟨u,List.mem_cons_self,good.1,?_⟩
        intro y hy py
        rcases List.mem_cons.mp hy with rfl|e
        · exact Int.le_refl _
        · exact ratio_trans good.1 pos py good.2 (least y e py)
      · refine ⟨x,List.mem_cons_of_mem u hx,pos,?_⟩
        intro y hy py
        rcases List.mem_cons.mp hy with rfl|e
        · omega
        · exact least _ e py
    · obtain ⟨x,hx,pos⟩ := ex
      refine ⟨x,hx,pos,?_⟩
      intro y hy py
      rcases List.mem_cons.mp hx with rfl|e
      · rcases List.mem_cons.mp hy with rfl|e
        · exact Int.le_refl _
        · exact False.elim (tail ⟨_,e,py⟩)
      · exact False.elim (tail ⟨_,e,pos⟩)

/-- An edge exists whenever a nonzero support direction has a tie.
All four integer parameters are derived from actual entries of V. -/
theorem facet_of_tie (zero : O ∈ V) (top : MaxAt V v t)
    (hw : w ∈ V) (eq : dot w t = dot v t) (ne : v ≠ w)
    (det : determinant t s = 1) (hp : 0 < p) (hq : 0 < q) :
    ∃ f, Facet V f ∧ OnGrid p q f ∧ f.t = t ∧ f.s = s ∧ f.m = dot v t := by
  let P (x : Site) := dot x t = dot v t
  obtain ⟨a,ha,tiea,maxa⟩ := list_peak V P (fun z => dot z s) ⟨v,top.1,rfl⟩
  obtain ⟨d,hd,tied,mind⟩ := list_peak V P (fun z => -dot z s) ⟨v,top.1,rfl⟩
  have nonneg : 0 ≤ dot v t := by
    have e := top.2 O zero
    rwa [dot_symm O,dot_zero] at e
  have span (x : Site) (hx : x ∈ V) (e : dot x t = dot v t) :
      dot d s ≤ dot x s ∧ dot x s ≤ dot a s := by
    have := mind _ hx e
    exact ⟨by omega,maxa x hx e⟩
  have less : dot d s < dot a s := by
    have := span v top.1 rfl
    have := span w hw eq
    have e : dot v s ≠ dot w s := fun bad =>
      ne (dot_pair_injective (t:=t) (s:=s) (by omega) eq.symm bad)
    omega
  let f : Face := ⟨p,q,hp,hq,t,s,det,dot v t,nonneg,dot d s,dot a s,less⟩
  refine ⟨f,⟨top.2,span,?_⟩,⟨rfl,rfl⟩,rfl,rfl,rfl⟩
  intro hi
  cases hi
  · exact ⟨d,hd,tied,rfl⟩
  · exact ⟨a,ha,tiea,rfl⟩

end Arena.Point
