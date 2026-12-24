import Arena.PinInner
import Arena.AltTraceSetup

/-! Completeness of polygon rejection. The witness is finite but no
effective advance bound is assumed on any of its dimensions. -/
namespace Arena.Finite
open Arena.Point Arena.Slope Arena.Pinned

variable {b a : Field} {xs : Table} {H g : Signed} {p q D K R : Nat} {V : List Site}

theorem PolygonNo.of_hull (s : Setting b p q D g)
    (env : PinnedEnvelope b (sources xs) a H) (mem : LinkedList b p q V)
    (pl : HasPlane V) (near : NearHull p q V H K)
    (sh : Shape (lifted p q V) (p*q) H) (no : ¬ PinPossible b xs a) :
    PolygonNo b p q xs a := by
  obtain ⟨L,all,gen⟩ := all_genuine env s mem pl near sh
  have ph := Alt.Trace.true_phases env s mem pl near
  obtain ⟨N,cs,A,ns,P,Q,J,ms,R,code,gate,setup⟩ :=
    Alt.Trace.true_setup env s mem pl near sh no gen all
  obtain ⟨T,scope⟩ := scope_exists H ns P Q J N L
  let r := R+T
  obtain ⟨t,eq⟩ := sh.encode
  subst H
  have ok := setup r (by unfold r; omega)
  obtain ⟨B,hB⟩ := true_inner s pl (Nat.mul_pos s.hp s.hq) ok env gen
    (scope r (by unfold r; omega)) code near ph
  exact ⟨lifted p q V,t,N,cs,A,ns,P,Q,J,L,ms,r,B,ok,gate,hB⟩

theorem PolygonNo.complete (s : Setting b p q D g) (area : HasArea b p q)
    (no : ¬ PinPossible b xs a) : PolygonNo b p q xs a := by
  obtain ⟨H,env⟩ := capped_envelope s.stable s.grad (origin_pin xs) a
  obtain ⟨V,mem,zero,bd⟩ := linked_list s
  obtain ⟨v,w,lv,lw,det⟩ := area
  have pl : HasPlane V := ⟨zero,v,(mem _).mpr lv,w,(mem _).mpr lw,det⟩
  obtain ⟨K,near⟩ := hull env s mem (polygon_tests s mem pl (budgetRadius p q)) pl bd
  exact PolygonNo.of_hull s env mem pl near (plane_shape env s mem pl bd) no

#print axioms PolygonNo.complete
end Arena.Finite
