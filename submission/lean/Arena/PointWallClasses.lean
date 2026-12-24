import Arena.PointWallTail
import Arena.PointWallBounded

/-! Synchronize finite paths at all starting sites in the high end of
an integer strip. The step bound and the threshold are existential. -/
namespace Arena.Pinned

open Arena.Slope Arena.Point Arena.Alt.Trace

variable {P Q : Site → Prop} {d X Y x y z u : Site} {B k D p q n : Nat}
  {ns : List Site} {A : Int} {T : Site → Site → Prop}

theorem band_sync (det : determinant X Y ≠ 0) (orth : projection X d = 0)
    (pos : 0 < projection Y d) (B : Nat) (F : Nat → Site → Prop)
    (fast : ∀ x, ∃ N : Nat, ∀ n ≥ N, ∀ j : Nat, n ≤ j → F n (shift x (times j d))) :
    ∃ (n : Nat) (L : Int), ∀ x, (projection X x).natAbs ≤ B →
      L ≤ projection Y x → F n x := by
  let R := (radius Y+radius X)*(B+(projection Y d).natAbs)
  obtain ⟨N,top⟩ := finite_sync (fun x n => ∀ j : Nat, n ≤ j → F n (shift x (times j d)))
    fast (fortSquare R)
  refine ⟨N,(N:Int)*(projection Y d).natAbs,?_⟩
  intro x hx large
  obtain ⟨w,j,hw,hi,rfl⟩ := decompose (det_swap det) orth pos hx (k:=N) large
  have mem : w ∈ fortSquare R := (mem_fortSquare ..).mpr (by
    change radius w ≤ R at hw
    unfold radius at hw
    omega)
  exact top N (Nat.le_refl _) w mem j hi

theorem Tail.copy_route (tail : Tail P Q X Y d) (r : Route Q n x y) (A : Int) :
    ∃ N : Nat, ∀ j ≥ N, Route (fun w => P w ∧ A ≤ projection Y w) n
      (shift x (times j d)) (shift y (times j d)) := by
  induction r with
  | @here n x h =>
    obtain ⟨i,ok⟩ := tail.forward x
    obtain ⟨k,high⟩ := far tail.pos x A
    exact ⟨i+k,fun j hj => .here ⟨(ok j (by omega)).mpr h,high j (by omega)⟩⟩
  | @step n x y z h e r ih =>
    obtain ⟨i,ok⟩ := tail.forward x
    obtain ⟨k,high⟩ := far tail.pos x A
    obtain ⟨m,prev⟩ := ih
    exact ⟨i+k+m,fun j hj => .step ⟨(ok j (by omega)).mpr h,high j (by omega)⟩
      (adj_shift e _) (prev j (by omega))⟩

theorem Tail.paths (tail : Tail P Q X Y d) (B : Nat) (A : Int)
    (inv : ∀ x y, T x y → ∀ j : Nat, T (shift x (times j d)) (shift y (times j d)))
    (path : ∀ x, Q x → ∃ y, Reach Q x y ∧ T x y) :
    ∃ (n : Nat) (L : Int), ∀ x, (projection X x).natAbs ≤ B → L ≤ projection Y x →
      P x → Finds (fun w => P w ∧ A ≤ projection Y w) T n x := by
  apply band_sync tail.det tail.tangent tail.pos B
    (fun n x => P x → Finds (fun w => P w ∧ A ≤ projection Y w) T n x)
  intro x
  by_cases qx : Q x
  · obtain ⟨y,r,e⟩ := path x qx
    obtain ⟨m,rm⟩ := route_exists r
    obtain ⟨k,hk⟩ := tail.copy_route rm A
    exact ⟨k+m,fun n hn j hj _ => ⟨_,(hk j (by omega)).later (by omega),inv x y e j⟩⟩
  · obtain ⟨k,hk⟩ := tail.forward x
    exact ⟨k,fun n hn j hj p => False.elim (qx ((hk j (by omega)).mp p))⟩

theorem Tail.to_infinity (tail : Tail P Q X Y d)
    (A : Int) (x : Site) : ∃ n : Nat, ∀ j ≥ n,
      (P (shift x (times j d)) ↔ Q x) ∧ A ≤ projection Y (shift x (times j d)) := by
  obtain ⟨N,hN⟩ := tail.forward x
  obtain ⟨K,hK⟩ := far tail.pos x A
  exact ⟨N+K,fun j hj => ⟨hN j (by omega),hK j (by omega)⟩⟩

theorem Tail.keeps (tail : Tail P Q X Y d) (x : Site) (i : Nat) :
    projection X (shift x (times i d)) = projection X x := by
  rw [projection_shift,show projection X (times i d) = _ from projection_sc X _ _,tail.tangent,
    Int.mul_zero,Int.add_zero]

theorem Tail.limit (tail : Tail P Q X Y d)
    (A : Int) (R : Int → Prop)
    (keep : ∀ x, A ≤ projection Y x → P x → R (projection X x)) :
    ∀ x, Q x → R (projection X x) := by
  intro x hx
  obtain ⟨N,hN⟩ := tail.to_infinity A x
  obtain ⟨p,h⟩ := hN N (Nat.le_refl _)
  have := keep _ h (p.mpr hx)
  rwa [tail.keeps] at this

end Arena.Pinned
