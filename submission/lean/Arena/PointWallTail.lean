import Arena.PointWallLoop

/-! A table given by residues and clipped projections becomes periodic
in every fixed strip. Moving a finite walk to this far region preserves
all inequalities checked on its occupied sites. -/
namespace Arena.Pinned

open Arena.Slope Arena.Point Arena.Alt.Trace

structure Tail (P Q : Site → Prop) (X Y d : Site) : Prop where
  det : determinant X Y ≠ 0
  tangent : projection X d = 0
  pos : 0 < projection Y d
  inv : Alt.Trace.Invariant Q d
  fit : ∀ B : Nat, ∃ T : Int, ∀ x, (projection X x).natAbs ≤ B →
    T ≤ projection Y x → (P x ↔ Q x)

variable {P Q P' Q' : Site → Prop} {d X Y x y z u : Site} {B k D p q : Nat}
  {ns : List Site}

theorem Tail.of_uniform [DecidablePred P]
    (hp : 0 < p) (hq : 0 < q)
    (per : Finite.Uniform ns p q D (fun x => decide (P x)))
    (det : determinant X Y ≠ 0) (orth : projection X d = 0) (pos : 0 < projection Y d) :
    ∃ Q, Tail P Q X Y (times (p*q : Nat) d) := by
  let k := p*q
  have pk : 0 < k := Nat.mul_pos hp hq
  let h (x) : Int := if P x then 1 else 0
  have tab : Finite.Uniform ns k k D (fun x => h x - Finite.plane [] 1 x) := by
    intro x y he
    have e := (per.period pk pk (Nat.dvd_mul_right ..) (Nat.dvd_mul_left ..)) _ _ he
    have eq : P x ↔ P y := by simpa using e
    simp [h,eq,Finite.plane,Finite.support]
  have zero : Null [] d := by simp [Null]
  let g := Alt.Trace.sample ns [] k D h d
  have cy : Cyl (times k d) g := sample_cyl pk tab zero
  have tangent : projection X (times k d) = 0 := by
    rw [show projection X (times k d) = _ from projection_sc X _ _,orth,Int.mul_zero]
  have big : 0 < projection Y (times k d) := by
    rw [show projection Y (times k d) = _ from projection_sc Y _ _]
    exact Int.mul_pos (by omega) pos
  refine ⟨fun x => g x = 1,det,tangent,big,fun x => by rw [cy],?_⟩
  intro B
  obtain ⟨T,eq⟩ := (sample_along pk tab zero).bands (det_swap det) tangent big B
  refine ⟨T,fun x hx tx => ?_⟩
  have e : h x = g x := eq x hx tx
  rw [← e]
  simp [h]

theorem Tail.forward (tail : Tail P Q X Y d) (x : Site) :
    ∃ n : Nat, ∀ j ≥ n, P (shift x (times j d)) ↔ Q x := by
  obtain ⟨T,eq⟩ := tail.fit (projection X x).natAbs
  obtain ⟨N,hN⟩ := far tail.pos x T
  refine ⟨N,fun j hj => ?_⟩
  rw [eq _ (by rw [projection_shift,show projection X (times j d) = _ from projection_sc X _ _,
       tail.tangent,Int.mul_zero,Int.add_zero]) (hN j hj),tail.inv.many j]

theorem Tail.inter (tail : Tail P Q X Y d) (tail' : Tail P' Q' X Y d) :
    Tail (fun x => P x ∧ P' x) (fun x => Q x ∧ Q' x) X Y d := by
  refine ⟨tail.det,tail.tangent,tail.pos,fun x => by rw [tail.inv,tail'.inv],?_⟩
  intro B
  obtain ⟨T,eq⟩ := tail.fit B
  obtain ⟨U,ee⟩ := tail'.fit B
  exact ⟨max T U,fun x hx t => by rw [eq x hx (by omega),ee x hx (by omega)]⟩

theorem Tail.compl (tail : Tail P Q X Y d) :
    Tail (fun x => ¬ P x) (fun x => ¬ Q x) X Y d := by
  refine ⟨tail.det,tail.tangent,tail.pos,fun x => not_congr (tail.inv _),?_⟩
  intro B
  obtain ⟨T,eq⟩ := tail.fit B
  exact ⟨T,fun x hx t => not_congr (eq x hx t)⟩

theorem Tail.copy (tail : Tail P Q X Y d) (r : Reach Q x y) :
    ∃ n : Nat, ∀ j ≥ n, Reach P (shift x (times j d)) (shift y (times j d)) := by
  induction r with
  | base h =>
    obtain ⟨n,ok⟩ := tail.forward x
    exact ⟨n,fun j hj => .base ((ok j hj).mpr h)⟩
  | @step u v r e h ih =>
    obtain ⟨n,ok⟩ := tail.forward v
    obtain ⟨m,prev⟩ := ih
    exact ⟨m+n,fun j hj => (prev j (by omega)).step (adj_shift e _) ((ok j (by omega)).mpr h)⟩

end Arena.Pinned
