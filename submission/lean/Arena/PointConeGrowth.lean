import Arena.PointConeWide

/-!
A deep activation gives an unbounded family of finite histories inside
uniformly narrow tubes, measured in the direction perpendicular to a
single polar vector. All updates are confined to the open cone.
-/
namespace Arena.Point

open Arena.Slope

variable {b : Field} {c : Signed} {A B T : Site → Prop} {x y z v u X Y W : Site}
    {r M L R : Int} {p q : Nat}

theorem cone_tubes (hp : 0 < p) (hq : 0 < q) (per : Axial b p q) (hb : Stable b)
    (match' : ∀ z, r < projection X z → r < projection Y z → c z = b z)
    (pol : Polar b u) (pos : 0 < projection X u) (ny : 0 ≤ projection Y u)
    (base : ∀ x, A x → projection X x ≤ R ∨ projection Y x ≤ R)
    (deep : DeepFire c A X Y) :
    LongTubes (coneTable c X Y r) (ConeFire c A X Y r) (perp u) X r := by
  let W := perp u
  have det : determinant W X ≠ 0 := by unfold W; rw [perp_det]; omega
  have strip : Alt.Strip b p q (neg X) W := by
    apply Alt.strip_of_noFront hp hq hb per
    intro n hn
    apply pol
    unfold W
    rw [Alt.opposite_dot,projection_neg,projection_perp,Int.mul_zero,Int.add_zero,
      Int.mul_neg,Int.neg_neg]
    exact Int.mul_pos hn pos
  obtain ⟨D,K,active,period,game⟩ := strip
  let E := K + radius W
  obtain ⟨C,place⟩ := translated_corner det hp hq active period E
  let M := max R (r + ((determinant X Y).natAbs * C : Nat))
  have large : r ≤ M := by unfold M; omega
  by_cases small : Narrow (ConeFire c A X Y M) W
  · exact cone_narrow pos ny large small (fun x hx => by have := base x hx; unfold M; omega) deep
  obtain ⟨x,no⟩ := Classical.not_forall.mp (show ¬ ∀ x y,
    Reach (ConeFire c A X Y M) x y → projection W y ≤ projection W x + C from
    fun good => small ⟨C,good⟩)
  obtain ⟨y,no⟩ := Classical.not_forall.mp no
  obtain ⟨path,far⟩ := Classical.not_forall.mp no
  obtain ⟨J,bar⟩ := Planar.finite_path path X Y
  let B (z : Site) := ConeFire c A X Y M z ∧ projection X z ≤ J ∧ projection Y z ≤ J
  obtain ⟨a,ha,lo,hi,_⟩ := place (projection W x)
  have ex := bar.start
  have fx := ex.1.2.1
  have fy := ex.1.2.2
  have low := ex.2.1
  refine ⟨E+E,?_⟩
  intro L
  obtain ⟨t,ht,eq,rise,rise'⟩ := forward_both (Y:=Y) hp hq pos period ha (max J (J+1+L))
  let U := tube W (projection W t) E
  refine ⟨J+1,B,U,t,by omega,?_,?_,?_,by omega⟩
  · intro j hj
    have := hj.1
    exact ⟨.seed ⟨this.1,by have := this.2.1; omega,by have := this.2.2; omega⟩,
      by have := hj.2.1; omega⟩
  · intro j k gj gk lj lk
    have uj : U j := gj.start.resolve_left (fun h => by have := h.2.1; omega)
    have uk : U k := gk.start.resolve_left (fun h => by have := h.2.1; omega)
    unfold U tube at uj uk
    dsimp only [W] at uj uk ⊢
    omega
  · apply cone_bridge (r:=r) (b:=b) (J:=C) pos ny _ bar _ (game t ht)
    · rw [eq]; exact lo
    · change projection W t + E ≤ projection W y
      change projection W t = projection W a at eq
      omega
    · rw [eq]; exact hi
    · unfold M at fy; omega
    · intro z hx hy
      rw [coneTable,ite_eq_left (And.intro hx hy),match' z hx hy]
    · intro z hz
      have := hz.1.2.1
      have := hz.1.2.2
      have := hz.2.1
      have := hz.2.2
      exact ⟨by omega,by omega,by omega,fun nz => by have := rise' nz; omega⟩

end Arena.Point
