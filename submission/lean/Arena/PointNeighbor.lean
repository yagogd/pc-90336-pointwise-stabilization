import Arena.PointOrder

/-!
Select the other incident face by a minimum ratio of integral slacks.
This works for both angular orientations and also when the initial
support direction singles out just one vertex. A cyclic order of the
list of slopes is unnecessary.
-/
namespace Arena.Point

open Arena.Slope

variable {V : List Site} {f g : Face} {p q R : Nat} {hi : Bool}
    {x y u v w t s i j : Site} {k a : Int}

theorem orient_flip (hi : Bool) : orient (!hi) = -orient hi := by
  cases hi <;> simp [orient]

theorem orient_pair (hi : Bool) (x y : Int) :
    (orient hi*x)*(orient hi*y) = x*y := by
  cases hi <;> simp [orient,Int.neg_mul_neg]

theorem orient_twice (hi : Bool) (x : Int) : orient hi * (orient hi * x) = x := by
  cases hi <;> simp [orient]

theorem signed_frame (ne : v ≠ w) (hi : Bool) :
    ∃ i j a, 0 < a ∧ determinant i j = 1 ∧ radius j ≤ radius i + 1 ∧
      ∀ z, dot v z - dot w z = orient hi*a * determinant z i := by
  have diff {u r : Site} (e : u ≠ r) : vec u r ≠ O := by
    intro eq
    have := congrArg Prod.fst eq
    have := congrArg Prod.snd eq
    simp only [vec,O] at *
    exact e (Prod.ext (by omega) (by omega))
  cases hi
  · obtain ⟨i,j,a,ha,e,d,_,b⟩ := primitive_normal (diff (Ne.symm ne))
    refine ⟨i,j,a,ha,d,b,?_⟩
    intro z
    have g := congrArg (fun r => dot r z) e
    rw [dot_symm (vec ..),dot_vec,dot_symm z v,dot_symm z w,
      dot_left,normal_dot,det_flip z i] at g
    rw [g]
    simp [orient,Int.mul_neg,Int.neg_mul]
  · obtain ⟨i,j,a,ha,e,d,_,b⟩ := primitive_normal (diff ne)
    refine ⟨i,j,a,ha,d,b,?_⟩
    intro z
    have g := congrArg (fun r => dot r z) e
    rw [dot_symm (vec ..),dot_vec,dot_symm z v,dot_symm z w,
      dot_left,normal_dot,det_flip z i,Int.mul_neg] at g
    simp only [orient,ite_true,Int.one_mul]
    omega

theorem pivot_identity (line : ∀ z, dot v z-dot w z = orient hi*a*determinant z i)
    (t s x : Site) :
    a * determinant t s * (dot v i - dot x i) =
      (orient hi*(dot v s - dot x s)) * (dot v t - dot w t) -
      (orient hi*(dot v s - dot w s)) * (dot v t - dot x t) := by
  rw [Int.mul_assoc,Int.mul_sub,det_eval t s v i,det_eval t s x i,line t,line s,
    det_flip i s]
  rw [Int.mul_assoc (orient hi) a,Int.mul_assoc (orient hi) a,
    orient_pair,orient_twice]
  grind

theorem Facet.opposite (h : Facet V g) (src : MaxAt V v t)
    (hit : dot v g.t = g.m) (arc : 0 < orient hi * determinant t g.t) :
    Rim g (!hi) v := by
  obtain ⟨w,hw,r⟩ := h.ends (!hi)
  have pay : 0 ≤ orient hi * (dot w g.s - dot v g.s) := by
    apply Int.le_of_mul_le_mul_left _ arc
    rw [Int.mul_zero,orient_pair]
    have cmp := src.2 _ hw
    rw [det_expand g.orientation w t,det_expand g.orientation v t,r.1,hit,det_flip t g.t,
      Int.neg_mul,Int.neg_mul] at cmp
    rw [Int.mul_sub]
    omega
  have := h.range _ src.1 hit
  rw [r.2] at pay
  refine ⟨hit,?_⟩
  cases hi <;> simp [orient,EndRate] at pay ⊢ <;> omega

theorem pivot (plane : HasPlane V) (hp : 0 < p) (hq : 0 < q)
    (top : MaxAt V v t) (det : 0 < determinant t s)
    (first : ∀ w ∈ V, dot w t = dot v t →
      0 ≤ orient hi * (dot v s - dot w s)) :
    ∃ g, Facet V g ∧ OnGrid p q g ∧ radius g.s ≤ radius g.t + 1 ∧
      Rim g (!hi) v ∧ 0 < orient hi * determinant t g.t := by
  have ne : t ≠ O := by intro e; simp [e,determinant,O] at det
  let A (x : Site) := dot v t - dot x t
  let B (x : Site) := orient hi * (dot v s - dot x s)
  obtain ⟨u,hu,low⟩ := plane.strict top ne
  obtain ⟨w,hw,pos,minimal⟩ := least_ratio V A B ⟨u,hu,by unfold A; omega⟩
  have diff : v ≠ w := by intro e; simp [A,e] at pos
  obtain ⟨i,j,a,ha,un,small,line⟩ := signed_frame diff hi
  have arc : 0 < orient hi * determinant t i := by
    have e : A w = a * (orient hi * determinant t i) := by
      unfold A
      rw [line t,Int.mul_comm (orient hi) a,Int.mul_assoc]
    exact Int.lt_of_mul_lt_mul_left
      (show a*0 < a*(orient hi * determinant t i) by rw [← e,Int.mul_zero]; exact pos)
      (Int.le_of_lt ha)
  have next : MaxAt V v i := by
    refine ⟨top.1,?_⟩
    intro x hx
    have cmp : B w * A x ≤ B x * A w := by
      by_cases good : 0 < A x
      · exact minimal x hx good
      · have d : dot x t = dot v t := by unfold A at good; have := top.2 x hx; omega
        have zero : A x = 0 := by unfold A; omega
        rw [zero,Int.mul_zero]
        exact Int.mul_nonneg (first x hx d) (Int.le_of_lt pos)
    have cost : 0 ≤ dot v i - dot x i := by
      apply Int.le_of_mul_le_mul_left _ (Int.mul_pos ha det)
      rw [Int.mul_zero,pivot_identity line]
      unfold A B at cmp
      omega
    omega
  have tie : dot w i = dot v i := by
    have e := line i
    rw [show determinant i i = 0 by simp [determinant,Int.mul_comm],Int.mul_zero] at e
    omega
  obtain ⟨g,fg,grid,tg,sg,mg⟩ := facet_of_tie plane.1 next hw tie diff un hp hq
  have angle : 0 < orient hi * determinant t g.t := by rw [tg]; exact arc
  have end' := fg.opposite top (by rw [tg,mg]) angle
  exact ⟨g,fg,grid,by rw [tg,sg]; exact small,end',angle⟩

theorem Facet.neighbor (h : Facet V f) (plane : HasPlane V)
    (hv : v ∈ V) (r : Rim f hi v) :
    ∃ g, Facet V g ∧ OnGrid f.p f.q g ∧ radius g.s ≤ radius g.t + 1 ∧
      Rim g (!hi) v ∧ 0 < orient hi * determinant f.t g.t :=
  pivot plane f.hp f.hq (h.maximal hv r)
    (s:=f.s) (by rw [f.orientation]; decide) (fun _ hw e => h.gap r hw e)

theorem HasPlane.exposed (plane : HasPlane V) (hp : 0 < p) (hq : 0 < q)
    (t : Site) :
    ∃ f v, Facet V f ∧ OnGrid p q f ∧ radius f.s ≤ radius f.t + 1 ∧
      Rim f false v ∧ MaxAt V v t := by
  let d := if t = O then E O else t
  have nd : d ≠ O := by unfold d; split; decide; assumption
  let s := Slope.normal d
  have det : 0 < determinant d s := by
    rw [← normal_dot]
    exact norm_pos (a:=s) (by
      intro e
      have := congrArg Prod.fst e
      have := congrArg Prod.snd e
      simp only [s,Slope.normal,O] at *
      exact nd (Prod.ext (by omega) (by omega)))
  obtain ⟨v,maximal,first⟩ := plane.best d s
  obtain ⟨f,facet,grid,short,r,_⟩ := pivot (hi:=true) plane hp hq maximal det
    (fun w hw eq => by have := first w hw eq; simp [orient]; omega)
  refine ⟨f,v,facet,grid,short,r,?_⟩
  by_cases zero : t = O
  · exact ⟨maximal.1,fun _ _ => by rw [zero,dot_zero,dot_zero]; exact Int.le_refl _⟩
  · simpa only [d,ite_eq_right zero] using maximal

end Arena.Point
