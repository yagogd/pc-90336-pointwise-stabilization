import Arena.PointTube

/-!
A long transverse path of reached sites generates arbitrarily high
updates inside one tube. If there are no such paths, every component
above the cut was already confined to a tube. This argument uses a
single polar direction, even for a phase with opposed parallel fronts.
-/
namespace Arena.Point

open Arena.Slope

variable {b : Field} {c : Signed} {A B U T : Site → Prop}
    {x y z v w u X Y : Site} {p q N K : Nat} {r h m : Int}

def tube (X : Site) (m : Int) (N : Nat) (x : Site) : Prop :=
  (projection X x - m).natAbs ≤ N

theorem transverse_fire (det : determinant X Y ≠ 0) (match' : ∀ z, r ≤ projection Y z → c z = b z)
    (path : Reach B x y) (range : ∀ z, B z → r ≤ projection Y z ∧ projection Y z ≤ h)
    (test : Alt.Escape b K (neg Y) X v)
    (left : projection X x + (K + radius X : Nat) < projection X v)
    (right : projection X v + (K + radius X : Nat) ≤ projection X y)
    (top : h < projection Y v) :
    Grow c B (tube X (projection X v) (K+radius X)) v := by
  let U := tube X (projection X v) (K+radius X)
  let T (a : Site) := ¬ Grow c B U a ∧ U a
  let C := Reach T v
  apply Classical.byContradiction
  intro no
  have root : C v := .base ⟨no,by simp [U,tube]⟩
  have hi (z : Site) (hz : C z) : r ≤ projection Y z := by
    apply Int.le_of_not_gt
    intro low
    have meet := Planar.barrier det path hz.symm
      (fun a ha => .inr (Int.lt_of_lt_of_le low (range _ ha).1))
      (.inr (fun a ha => Int.lt_of_le_of_lt (range _ ha).2 top))
      (fun a ha => by have := ha.2; unfold U tube at this; omega)
      (.inr (fun a ha => by have := ha.2; unfold U tube at this; omega))
    obtain ⟨a,ba,ta⟩ := meet
    exact ta.1 (.seed ba)
  have quota (z : Site) (hz : C z) (room : Alt.HalfStrip K (neg Y) X v z) :
      Quota b C z := by
    have q := (Grow.out hz.finish.1 hz.finish.2).mono (Q:=C) (fun a e ha => by
      apply hz.step e
      refine ⟨ha,?_⟩
      unfold U tube
      have := projection_step X e
      have := projection_step X e.symm
      have := room.2
      omega)
    rw [SQuota,match' z (hi z hz)] at q
    unfold Quota
    omega
  obtain ⟨a,ha,_,far⟩ := test C root quota (projection Y v - r + 1)
  have := hi a ha
  rw [projection_neg,projection_neg] at far
  omega

theorem tubes_of_wide (hp : 0 < p) (hq : 0 < q)
    (det : determinant (perp u) Y ≠ 0) (up : 0 < projection Y u)
    (match' : ∀ z, r ≤ projection Y z → c z = b z)
    (strip : Alt.Strip b p q (neg Y) (perp u))
    (wide : ¬ Narrow (fun z => Fire c A z ∧ r ≤ projection Y z) (perp u)) :
    LongTubes c A (perp u) Y r := by
  obtain ⟨D,K,active,per,game⟩ := strip
  let X := perp u
  let W := K + radius X
  obtain ⟨C,place⟩ := translated_corner det hp hq active per W
  obtain ⟨x,no⟩ := Classical.not_forall.mp (show ¬ ∀ x y,
    Reach (fun z => Fire c A z ∧ r ≤ projection Y z) x y →
      projection X y ≤ projection X x + C from fun good => wide ⟨C,good⟩)
  obtain ⟨y,no⟩ := Classical.not_forall.mp no
  obtain ⟨path,far⟩ := Classical.not_forall.mp no
  obtain ⟨M,bar⟩ := Planar.finite_path path Y Y
  let B (z : Site) := (Fire c A z ∧ r ≤ projection Y z) ∧ projection Y z ≤ M ∧ projection Y z ≤ M
  have range (z : Site) (hz : B z) : r ≤ projection Y z ∧ projection Y z ≤ M :=
    ⟨hz.1.2,hz.2.1⟩
  obtain ⟨a,ha,lo,hi,_⟩ := place (projection X x)
  have ne : u ≠ O := fun e => by simp [e,projection,O] at up
  refine ⟨W+W,?_⟩
  intro L
  obtain ⟨t,ht,eq,_,_,rise⟩ := forward_target det hp hq ne (Int.le_of_eq (projection_perp u).symm)
    (Int.le_of_lt up) per ha (max M (M+1+L))
  have here := rise up
  have m := range x bar.start
  let U := tube X (projection X t) W
  refine ⟨M+1,B,U,t,by omega,fun z hz => ⟨hz.1.1,by have := hz.2.1; omega⟩,?_,?_,by omega⟩
  · intro j k gj gk lj lk
    have uj : U j := gj.start.resolve_left (fun h => by have := h.2.1; omega)
    have uk : U k := gk.start.resolve_left (fun h => by have := h.2.1; omega)
    unfold U tube at uj uk
    dsimp only [X] at uj uk
    omega
  · apply transverse_fire det match' bar range (game t ht)
    · rw [eq]; exact lo
    · change projection X t + W ≤ projection X y
      change projection X t = projection X a at eq
      change projection X a + W ≤ projection X x + C at hi
      omega
    · omega

theorem tubes_of_narrow (narrow : Narrow (fun z => Fire c A z ∧ r ≤ projection Y z) X)
    (base : ∀ z, A z → projection Y z < r)
    (reach : ∀ L : Int, ∃ z, Fire c A z ∧ L < projection Y z) : LongTubes c A X Y r := by
  obtain ⟨W,width⟩ := narrow
  refine ⟨W,?_⟩
  intro L
  let h := r + radius Y + 1
  obtain ⟨z,gz,fz⟩ := reach (max r (h+L))
  let C := Reach (fun x => Fire c A x ∧ r ≤ projection Y x) z
  let B (x : Site) := C x ∧ projection Y x < h
  have root : C z := .base ⟨gz,by omega⟩
  refine ⟨h,B,C,z,by dsimp [h]; omega,fun x hx => ⟨hx.1.finish.1,hx.2⟩,?_,?_,by omega⟩
  · intro x y gx gy _ _
    have cx : C x := gx.start.elim And.left id
    have cy : C y := gy.start.elim And.left id
    exact width y x (cy.symm.trans cx)
  · apply Grow.trim gz root
    intro x hx _ out
    have hi : h ≤ projection Y x := Int.le_of_not_gt (fun e => out ⟨hx,e⟩)
    refine ⟨fun ax => Int.not_le_of_gt (base x ax) hx.finish.2,fun _ => ⟨hx,Int.le_refl _,?_⟩⟩
    intro y e gy
    exact hx.step e ⟨gy,by have := projection_step Y e.symm; dsimp [h] at hi; omega⟩

theorem shoots_of_reach (hp : 0 < p) (hq : 0 < q) (per : Axial b p q) (hb : Stable b)
    (match' : ∀ z, r ≤ projection Y z → c z = b z)
    (pol : Polar b u) (up : 0 < projection Y u)
    (base : ∀ z, A z → projection Y z < r)
    (reach : ∀ L : Int, ∃ z, Fire c A z ∧ L < projection Y z) :
    Shoots c A Y := by
  have det : determinant (perp u) Y ≠ 0 := by
    have eq : determinant (perp u) Y = -projection Y u := by
      simp only [perp,determinant,projection]; grind
    omega
  have growth : LongTubes c A (perp u) Y r := by
    by_cases small : Narrow (fun z => Fire c A z ∧ r ≤ projection Y z) (perp u)
    · exact tubes_of_narrow small base reach
    apply tubes_of_wide hp hq det up match' _ small
    apply Alt.strip_of_noFront hp hq hb per
    intro n hn
    apply pol
    rw [Alt.opposite_dot,projection_neg,projection_perp,Int.mul_zero,Int.add_zero,
      Int.mul_neg,Int.neg_neg]
    exact Int.mul_pos hn up
  let v := times ((p:Int)*q) u
  have rise : 0 < projection Y v := by
    rw [show v = _ from rfl,projection_times]
    exact Int.mul_pos (Int.mul_pos (by omega) (by omega)) up
  have null : projection (perp u) v = 0 := by
    rw [show v = _ from rfl,projection_times,projection_perp,Int.mul_zero]
  apply growth.shoots det (fun x hx => by rw [match' x hx]; have := hb x; omega) rise null
  intro x hx
  have high : r ≤ projection Y (shift x v) := by rw [projection_shift]; omega
  have e : shift x v = moveBy p q (q*u.1,p*u.2) x := by
    simp only [shift,v,times,moveBy,Prod.ext_iff]; grind
  rw [match' x hx,match' _ high,e]
  exact Int.le_of_eq (congrArg Int.ofNat (per x (q*u.1) (p*u.2)).symm)

end Arena.Point
