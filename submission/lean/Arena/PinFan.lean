import Arena.PinSide
import Arena.FiniteShapeClosure

/-! A finite angular cover at the vertices of the true hull and
periodic collars on the rays give the exact finite description of the
pinned envelope. This is a structure theorem, not an algorithm for
choosing the correct table. -/
namespace Arena.Pinned
open Arena.Slope Arena.Point
open Arena.Finite (support plane)

structure Sector (p q : Nat) (V : List Site) (H : Signed) where
  X : Site
  Y : Site
  v : Site
  g : Signed
  R : Nat
  det : determinant X Y ≠ 0
  aff : Affine p q v g
  mx : ∀ x, Cone X Y 0 x → support (lifted p q V) x = projection (liftSlope p q v) x
  exact' : ∀ x, Cone X Y R x → H x = g x

def Fan (p q : Nat) (V : List Site) (H : Signed) :=
  ∃ L : List (Sector p q V H), ∀ x, ∃ e ∈ L, Cone e.X e.Y 0 x

variable {b c a : Field} {xs : List (Site × Nat)} {H g h : Signed}
  {p q D R B : Nat} {f f' : Face} {X Y x y z u v w : Site} {i j A k m : Int}
  {V : List Site} {d : Signed} {hi : Bool}

theorem sector_of_face (env : Finite.PinnedEnvelope b (Finite.sources xs) a H)
    (u : Setting b p q D d) (mem : LinkedList b p q V) (pl : HasPlane V)
    (near : NearHull p q V H B) (grid : OnGrid p q f) (fa : Facet V f) :
    ∃ e : Sector p q V H, ∀ v x, Point.Rim f false v → MaxAt V v (liftSlope p q x) →
      Cone e.X e.Y 0 x := by
  obtain ⟨v,hv,r⟩ := fa.ends false
  obtain ⟨k,other,gr,_,r',angle⟩ := fa.neighbor pl hv r
  have vert : Vertex V f k v false := ⟨gr,fa,other,hv,r,r',angle⟩
  have uf : Setting b f.p f.q D d := by rw [grid.1,grid.2]; exact u
  obtain ⟨g,m,af,⟨L,hL⟩,_⟩ := vertex_rigid env uf (by rw [grid.1,grid.2]; exact mem)
    pl (B:=B) (by rw [grid.1,grid.2]; exact near) vert
  rw [grid.1,grid.2] at af
  have eq (x : Site) := vert.cone x
  simp only [grid.1,grid.2] at eq
  let e : Sector p q V H := ⟨_,_,v,fun x => g x + m,L,vert.det,af.plus _,
    fun x hx => lift_max pl.1 ((eq x).mp hx),fun x hx => by have := hL _ hx; omega⟩
  refine ⟨e,?_⟩
  intro w x rw' mx
  have same := r.unique rw'
  subst w
  exact (eq x).mpr mx

theorem fan (env : Finite.PinnedEnvelope b (Finite.sources xs) a H)
    (u : Setting b p q D d) (mem : LinkedList b p q V)
    (pl : HasPlane V) (bd : BoundedList V R) (near : NearHull p q V H B) :
    Fan p q V H := by
  let P (fs : List Face) := ∃ L : List (Sector p q V H), ∀ f ∈ fs, ∀ v x,
    Point.Rim f false v → MaxAt V v (liftSlope p q x) → ∃ e ∈ L, Cone e.X e.Y 0 x
  let fs := faceList u.hp u.hq V R
  have make (l : List Face) (subset : ∀ f ∈ l, f ∈ fs) : P l := by
    induction l with
    | nil => exact ⟨[],by simp⟩
    | cons f l ih =>
      obtain ⟨grid,_,fa⟩ := (faceList_spec u.hp u.hq).mp (subset f List.mem_cons_self)
      obtain ⟨e,he⟩ := sector_of_face env u mem pl near grid fa
      obtain ⟨L,hL⟩ := ih (fun g hg => subset g (.tail _ hg))
      refine ⟨e::L,fun g hg v x r mx => ?_⟩
      rcases List.mem_cons.mp hg with rfl|hg
      · exact ⟨e,List.mem_cons_self,he v x r mx⟩
      · obtain ⟨w,hw,inside⟩ := hL _ hg _ _ r mx
        exact ⟨w,.tail _ hw,inside⟩
  obtain ⟨L,hL⟩ := make fs (fun _ h => h)
  refine ⟨L,fun x => ?_⟩
  obtain ⟨f,v,fa,grid,small,r,mx⟩ := pl.exposed u.hp u.hq (liftSlope p q x)
  exact hL f ((faceList_spec u.hp u.hq).mpr ⟨grid,⟨fa.t_bound bd,small⟩,fa⟩) v x r mx

theorem Fan.chambers (fan' : Fan p q V H) (hp : 0 < p) (hq : 0 < q) :
    ∃ ns B, Alt.ThinList ns ∧ Finite.Chambers ns B (p*q)
      (fun x => H x - plane (lifted p q V) (p*q) x) := by
  obtain ⟨L,hL⟩ := fan'
  obtain ⟨B,hB⟩ := bound_list Sector.R L
  let ns := L.flatMap (fun e => [e.X,e.Y])
  refine ⟨ns,B+1,?_,?_⟩
  · intro n hn
    obtain ⟨e,_,h⟩ := List.mem_flatMap.mp hn
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · exact det_nz e.det
    · exact det_nz (det_swap e.det)
  intro x y cong aligned
  obtain ⟨e,he,hx⟩ := hL x
  have ax := aligned e.X (List.mem_flatMap.mpr ⟨e,he,by simp⟩)
  have ay := aligned e.Y (List.mem_flatMap.mpr ⟨e,he,by simp⟩)
  have h : Cone e.X e.Y e.R x ∧ Cone e.X e.Y e.R y := by
    have := hB e he
    unfold Cone at hx ⊢
    unfold Alt.Aligned at ax ay
    omega
  apply Finite.lift_chamber hp hq e.aff cong (e.mx _ hx)
    (e.mx _ (cone_nested _ _ 0 e.R (Nat.zero_le _) _ h.2))
  rw [e.exact' x h.1,e.exact' y h.2]

theorem polygon_tests (u : Setting b p q D d) (mem : LinkedList b p q V)
    (pl : HasPlane V) (R : Nat) : PolygonTests b p q V D R := by
  apply Alt.accepted_sound u.per u.stable
  constructor
  · intro f grid _ fa
    exact face_complete (D:=D) (d:=d) (by rw [grid.1,grid.2]; exact u) pl
      (by rw [grid.1,grid.2]; exact mem) fa _
  · intro f g v hi grid _ _ vert
    exact corner_complete (D:=D) (d:=d) (by rw [grid.1,grid.2]; exact u) pl
      (by rw [grid.1,grid.2]; exact mem) vert

theorem plane_shape (env : Finite.PinnedEnvelope b (Finite.sources xs) a H)
    (u : Setting b p q D d) (mem : LinkedList b p q V)
    (pl : HasPlane V) (bd : BoundedList V R) :
    Finite.Shape (lifted p q V) (p*q) H := by
  obtain ⟨B,hB⟩ := hull env u mem (polygon_tests u mem pl R) pl bd
  obtain ⟨ns,M,thin,ch⟩ := (fan env u mem pl bd hB).chambers u.hp u.hq
  have pos := Nat.mul_pos u.hp u.hq
  exact env.shape u.hp u.hq u.per pos pos thin ch (hB.rounded u.hp u.hq)

theorem polygon_shape (env : Finite.PinnedEnvelope b (Finite.sources xs) a H)
    (u : Setting b p q D d) (area : HasArea b p q) :
    ∃ V, LinkedList b p q V ∧ Finite.Shape (lifted p q V) (p*q) H := by
  obtain ⟨V,mem,zero,bd⟩ := linked_list u
  obtain ⟨v,w,lv,lw,det⟩ := area
  have pl : HasPlane V := ⟨zero,v,(mem _).mpr lv,w,(mem _).mpr lw,det⟩
  exact ⟨V,mem,plane_shape env u mem pl bd⟩

#print axioms polygon_shape

end Arena.Pinned
