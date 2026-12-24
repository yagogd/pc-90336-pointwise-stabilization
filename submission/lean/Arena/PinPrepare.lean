import Arena.PinCheck

/-! Construction of all local route witnesses. A larger activation
threshold works simultaneously for the finitely many sectors. -/
namespace Arena.Pinned
open Arena.Point Arena.Slope

variable {b c a : Field} {xs : List (Site × Nat)} {H g h f : Signed}
  {p q D J d N R B C : Nat} {X Y z : Site} {i j M L m : Int} {e : Panel}
  {V : List Site} {dx dy : Bool}

theorem prepare_plain (env : Finite.PinnedEnvelope b (Finite.sources xs) a H)
    (hd : GradientBound b D) (sh : Finite.Shape V (p*q) H)
    (det : determinant e.X e.Y ≠ 0) (af : Affine p q e.v e.f)
    (ph : PhaseData b c p q e.f) (rec' : Recurrent c)
    (fixed : Fixed H e.f e.m e.X e.Y) (inside : Inside H e.f (e.m+1) e.X e.Y e.i e.j)
    (simple : e.wall = false) (x : Way c p q e.f e.X e.Y B) (y : Way c p q e.f e.Y e.X C)
    (floor : ∃ T : Nat, ∀ z, T < radius z → e.f z + e.m ≤ H z) :
    ∃ N, PanelCheck b p q xs H N e := by
  obtain ⟨K,hK⟩ := pin_box xs e.X e.Y
  obtain ⟨R,hr⟩ := fixed
  obtain ⟨J,sf⟩ := af.slope_bound ph.hp ph.hq
  obtain ⟨T,ht⟩ := floor
  let M := max K ((R:Int) + (radius e.X * T : Nat) + (radius e.Y * T : Nat))
  have flat (z) (hz : Cone e.X e.Y R z) : H z = e.f z + e.m := by have := hr z hz; omega
  have fixed : Fixed H e.f e.m e.X e.Y := ⟨R,hr⟩
  have tab := sh.strict_upper ph.hp ph.hq af e.m
  obtain ⟨U,n,left⟩ := cross_ready tab det flat inside
    (x.cross ph rec' env det hd sf fixed e.i) (M+radius e.Y+1)
  obtain ⟨W,k,right⟩ := cross_ready tab (det_swap det) (fun z hz => flat z (And.symm hz))
    inside.swap (y.cross ph rec' env (det_swap det) hd sf fixed.swap e.j) (M+radius e.X)
  let L := max (max U W) (M+radius e.X+radius e.Y+1)
  let A := L+armBudget p q e.Y+armBudget p q e.X+radius e.Y+radius e.X+B+C
  refine ⟨A.toNat,det,af,inside,c,M,L,R,k,ph,?_,flat,by unfold L; omega,
    right.later (by unfold L; omega),?_⟩
  · intro z hz
    have := hK z hz
    unfold M
    omega
  rw [simple,ite_eq_right (by decide : ¬ false = true)]
  refine ⟨B,C,n,x,y,?_,left.later (by unfold L; omega),by unfold M; omega,
    by unfold A; omega⟩
  intro z gap
  have small : radius z ≤ T := Nat.le_of_not_gt (fun e => Int.not_le_of_gt gap (ht z e))
  have ux : (projection e.X z).natAbs ≤ radius e.X * T := dot_bound e.X z small
  have uy : (projection e.Y z).natAbs ≤ radius e.Y * T := dot_bound e.Y z small
  unfold M
  omega

theorem prepare_wall (env : Finite.PinnedEnvelope b (Finite.sources xs) a H)
    (hd : GradientBound b D) (sh : Finite.Shape V (p*q) H)
    (det : determinant e.X e.Y ≠ 0) (af : Affine p q e.v e.f)
    (ph : PhaseData b c p q e.f) (rec' : Recurrent c)
    (fixed : Fixed H e.f e.m e.X e.Y) (inside : Inside H e.f (e.m+1) e.X e.Y e.i e.j)
    (wall : e.wall = true) (x : ¬ReverseOffer c p q e.X e.Y dx)
    (y : ¬ReverseOffer c p q e.Y e.X dy) (no : dy = false → ¬FullFront c e.X)
    (cost : Coercive (Cone e.X e.Y) e.f e.X) (jump : JumpProof b p q e.v e.X e.Y d)
    (across : ∃ T : Int, ∀ z, T ≤ projection e.X z → e.m ≤ H z - e.f z) :
    ∃ N, PanelCheck b p q xs H N e := by
  obtain ⟨K,hK⟩ := pin_box xs e.X e.Y
  obtain ⟨R,hr⟩ := fixed
  obtain ⟨J,sf⟩ := af.slope_bound ph.hp ph.hq
  obtain ⟨B,w,drain⟩ := drain_ready (sh.strict_lower ph.hp ph.hq af e.m) det env ph.good inside across
  let M := max (max K B) ((R:Int)+d)
  have flat (z) (hz : Cone e.X e.Y R z) : H z = e.f z + e.m := by have := hr z hz; omega
  have fixed : Fixed H e.f e.m e.X e.Y := ⟨R,hr⟩
  have tab := sh.strict_upper ph.hp ph.hq af e.m
  obtain ⟨U,n,left⟩ := spill_ready tab det ph rec' env.localize.good flat e.i (M+radius e.Y+1)
  rw [cone_swap] at cost
  obtain ⟨W,k,right⟩ := cross_ready tab (det_swap det) (fun z hz => flat z (And.symm hz))
    inside.swap (cross_positive ph env cost (det_swap det) hd sf fixed.swap y e.j) (M+radius e.X)
  rw [cone_swap] at cost
  let L := max (max U W) (M+radius e.X+radius e.Y+1)
  let A := L+armBudget p q e.Y+armBudget p q e.X
  refine ⟨A.toNat,det,af,inside,c,M,L,R,k,ph,?_,flat,by unfold L; omega,
    right.later (by unfold L; omega),?_⟩
  · intro z hz
    have := hK z hz
    unfold M
    omega
  rw [ite_eq_left wall]
  exact ⟨dx,dy,d,w,n,x,y,no,cost,jump,drain.later (by unfold M; omega),
    left.later (by unfold L; omega),by unfold M; omega,by unfold A; omega⟩

#print axioms prepare_plain
#print axioms prepare_wall
end Arena.Pinned
