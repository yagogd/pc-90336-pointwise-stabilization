import Arena.PinRigid
import Arena.TiltCorner
import Arena.AltSolve
import Arena.FiniteChambers
import Arena.PointSharp

/-! The polygon selected in the necessity proof for Levine bounds
every pinned envelope additively in both directions. The integer
support function is scaled by the area of one period cell. -/
namespace Arena.Pinned
open Arena.Slope Arena.Point
open Arena.Finite (support plane)

def lifted (p q : Nat) (V : List Site) := V.map (liftSlope p q)

def NearHull (p q : Nat) (V : List Site) (H : Signed) (B : Nat) : Prop :=
  ∀ x, ((p:Int)*q*H x - support (lifted p q V) x).natAbs ≤ B

variable {b c a : Field} {xs : List (Site × Nat)} {H g h : Signed}
  {p q D R B : Nat} {f : Face} {X Y x y z u v w : Site} {i j A k m : Int}
  {V : List Site} {d : Signed}

theorem lift_ge (mem : v ∈ V) (x : Site) :
    dot (liftSlope p q v) x ≤ support (lifted p q V) x :=
  Finite.support_ge (List.Mem.tail _ (List.mem_map.mpr ⟨v,mem,rfl⟩)) x

theorem lift_hit (zero : O ∈ V) (x : Site) :
    ∃ v ∈ V, support (lifted p q V) x = dot (liftSlope p q v) x := by
  obtain ⟨n,hn,e⟩ := Finite.support_hit (lifted p q V) x
  rcases List.mem_cons.mp hn with rfl|hn
  · exact ⟨O,zero,by simpa [dot,liftSlope,projection,O] using e⟩
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hn
    exact ⟨v,hv,e⟩

theorem lift_max (zero : O ∈ V) (mx : MaxAt V v (liftSlope p q x)) :
    support (lifted p q V) x = dot (liftSlope p q v) x := by
  apply Int.le_antisymm _ (lift_ge mx.1 _)
  obtain ⟨a,ma,e⟩ := lift_hit (p:=p) (q:=q) zero x
  rw [e,lift_pairing,lift_pairing]
  exact mx.2 a ma

theorem hull_lower (env : Finite.PinnedEnvelope b (Finite.sources xs) a H)
    (u : Setting b p q D d) (mem : LinkedList b p q V) :
    ∃ B : Nat, ∀ x, support (lifted p q V) x ≤ (p:Int)*q*H x+B := by
  let P (v : Site) (n : Nat) := v ∈ V → ∀ x,
    dot (liftSlope p q v) x ≤ (p:Int)*q*H x + n
  have one (v : Site) : ∃ n, ∀ k ≥ n, P v k := by
    by_cases mv : v ∈ V
    · have acc := ((mem v).mp mv).accessible u.stable
      obtain ⟨h,ah,loc⟩ := acc
      obtain ⟨K,hK⟩ := pinned_lower env u.hp u.hq ⟨h,ah,loc⟩ ah
      obtain ⟨L,hL⟩ := ah.error u.hp u.hq
      refine ⟨p*q*K+L,fun n hn _ x => ?_⟩
      have := hL x
      have cmp := Int.mul_le_mul_of_nonneg_left (hK x)
        (show 0 ≤ (p:Int)*q from Int.mul_nonneg (by omega) (by omega))
      rw [Int.mul_neg,Int.mul_sub] at cmp
      have e : (p:Int)*q*K = ↑(p*q*K : Nat) := by simp
      omega
    · exact ⟨0,fun _ _ h => False.elim (mv h)⟩
  obtain ⟨B,hB⟩ := finite_sync P one V
  refine ⟨B,fun x => ?_⟩
  obtain ⟨v,hv,e⟩ := lift_hit (p:=p) (q:=q) ((mem O).mpr .start) x
  rw [e]
  exact hB B (Nat.le_refl _) v hv hv x

theorem chosen_fan (tests : PolygonTests b p q V D R)
    (pl : HasPlane V) (bound : BoundedList V R)
    (hp : 0 < p) (hq : 0 < q) (per : Axial b p q) :
    ∃ L : List (Entry b D R), Covers L ∧ ∀ x, ∃ e ∈ L,
      (e.wing false).zone 0 x ∧ OnGrid p q e.face ∧
        support (lifted p q V) x = dot (liftSlope p q (e.wing false).v) x := by
  let fs := faceList hp hq V R
  let P (e : Entry b D R) := ∀ hi, FitsWing V fs (e.wing hi)
  have supply (f : Face) (hf : f ∈ fs) : ∃ e : Entry b D R, e.face = f ∧ P e := by
    obtain ⟨grid,short,facet⟩ := (faceList_spec hp hq).mp hf
    obtain ⟨c,no⟩ := tests.faces _ grid short facet
    obtain ⟨wing,fit⟩ := Classical.axiomOfChoice (tests.wing pl bound hp hq hf)
    have pb : Axial b f.p f.q := by rw [grid.1,grid.2]; exact per
    exact ⟨⟨f,wing,pb,c,no⟩,rfl,fit⟩
  obtain ⟨L,all,hit⟩ := collect_entries fs P supply
  have chosen (x) : ∃ e ∈ L, (e.wing false).zone 0 x ∧ OnGrid p q e.face ∧
      support (lifted p q V) x = dot (liftSlope p q (e.wing false).v) x := by
    obtain ⟨f,v,fa,grid,small,r,mx⟩ := pl.exposed hp hq (liftSlope p q x)
    obtain ⟨e,he,eq⟩ := hit f ((faceList_spec hp hq).mpr ⟨grid,⟨fa.t_bound bound,small⟩,fa⟩)
    subst f
    have same : v = (e.wing false).v := r.unique ⟨(e.wing false).along,(e.wing false).rate⟩
    refine ⟨e,he,(all e he false).2 v x r ?_,grid,by rw [←same]; exact lift_max pl.1 mx⟩
    rw [grid.1,grid.2]
    exact mx
  refine ⟨L,⟨fun e he hi => hit _ (all e he hi).1,fun x => ?_⟩,chosen⟩
  obtain ⟨e,he,h,_⟩ := chosen x
  exact ⟨e,he,false,h⟩

theorem hull_upper (loc : Local b H) (u : Setting b p q D d)
    (tests : PolygonTests b p q V D R) (pl : HasPlane V) (bd : BoundedList V R) :
    ∃ B : Nat, ∀ x, (p:Int)*q*H x ≤ support (lifted p q V) x + B := by
  obtain ⟨L,cover,hit⟩ := chosen_fan tests pl bd u.hp u.hq u.per
  obtain ⟨K,bound⟩ := cover.wings u.stable u.grad
  let P (e : Entry b D R) (n : Nat) := ∀ x,
    (e.face.p:Int)*e.face.q*(e.wing false).g x ≤
      dot (liftSlope e.face.p e.face.q (e.wing false).v) x + n
  have one (e : Entry b D R) : ∃ n, ∀ k ≥ n, P e k := by
    obtain ⟨B,hB⟩ := (e.wing false).aff.error e.face.hp e.face.hq
    exact ⟨B,fun k h x => by have := hB x; omega⟩
  obtain ⟨C,hC⟩ := finite_sync P one L
  refine ⟨C+p*q*((H O).natAbs+K),fun x => ?_⟩
  obtain ⟨e,he,hx,grid,eq⟩ := hit x
  have h := hC C (Nat.le_refl _) e he x
  rw [grid.1,grid.2,← eq] at h
  have top := bound H loc e he false x hx
  have cmp := Int.mul_le_mul_of_nonneg_left
    (show H x - (e.wing false).g x ≤ ↑((H O).natAbs+K : Nat) by omega)
    (show 0 ≤ (p:Int)*q from Int.mul_nonneg (by omega) (by omega))
  rw [Int.mul_sub] at cmp
  have conv : (p:Int)*q*↑((H O).natAbs+K : Nat) = ↑(p*q*((H O).natAbs+K) : Nat) := by simp
  rw [conv] at cmp
  omega

theorem hull (env : Finite.PinnedEnvelope b (Finite.sources xs) a H)
    (u : Setting b p q D d) (mem : LinkedList b p q V)
    (tests : PolygonTests b p q V D R) (pl : HasPlane V) (bd : BoundedList V R) :
    ∃ B : Nat, NearHull p q V H B := by
  obtain ⟨A,hA⟩ := hull_lower env u mem
  obtain ⟨C,hC⟩ := hull_upper env.localize u tests pl bd
  exact ⟨A+C,fun x => by have := hA x; have := hC x; omega⟩

end Arena.Pinned
