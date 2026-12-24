import Arena.PointWallClasses

/-! Eventual periodicity of connection to the box. If arbitrarily late
translates are connected, translate their last long subpaths backwards.
This gives an unbounded component of the limiting strip, hence a walk
by one period. Copying that walk propagates connection to every later
translate. -/
namespace Arena.Pinned

open Arena.Slope Arena.Point Arena.Alt.Trace

variable {P Q : Site → Prop} {d X Y x y z u : Site} {B k D p q n : Nat}
  {ns : List Site} {A M K i : Int}

theorem BoxReach.last (r : BoxReach P X Y M x) (above : M < A)
    (late : A ≤ projection Y x) : ∃ w, projection Y w ≤ A+radius Y ∧
      Reach (fun t => BoxReach P X Y M t ∧ A ≤ projection Y t) w x := by
  obtain ⟨w,wx,wy,path⟩ := r
  induction path with
  | base _ => omega
  | @step u v path e hv ih =>
    have bv : BoxReach P X Y M v := ⟨w,wx,wy,path.step e hv⟩
    by_cases h : A ≤ projection Y u
    · obtain ⟨s,a,b⟩ := ih h
      exact ⟨s,a,b.step e ⟨bv,late⟩⟩
    have := projection_step Y e
    exact ⟨v,by omega,.base ⟨bv,late⟩⟩

theorem BoxReach.at_end (r : BoxReach P X Y M x) : P x := by
  obtain ⟨_,_,_,path⟩ := r
  exact path.finish

theorem BoxReach.append (r : BoxReach P X Y M x) (p : Reach P x y) :
    BoxReach P X Y M y := by
  obtain ⟨w,a,b,r⟩ := r
  exact ⟨w,a,b,r.trans p⟩

theorem Tail.box_loop (tail : Tail P Q X Y d)
    (bound : ∀ z, BoxReach P X Y M z → (projection X z).natAbs ≤ B)
    (often : ∀ n : Nat, ∃ j ≥ n, BoxReach P X Y M (shift x (times (j : Nat) d))) :
    Reach Q x (shift x d) := by
  let V (w) := Q w ∧ (projection X w).natAbs ≤ B
  have inv : Alt.Trace.Invariant V d := by
    intro w
    unfold V
    rw [tail.inv,projection_shift,tail.tangent,Int.add_zero]
  have wide : Escapes V x := by
    obtain ⟨T,eq⟩ := tail.fit B
    let A := max T (M+1)
    obtain ⟨N,high⟩ := far tail.pos x A
    intro n
    obtain ⟨j,hj,b⟩ := often (N + A.natAbs + radius Y + radius Y*n + 1)
    obtain ⟨w,low,path⟩ := b.last (A:=A) (by unfold A; omega) (high j (by omega))
    have r : Reach V w (shift x (times j d)) := path.mono (by
      intro z hz
      have small := bound _ hz.1
      exact ⟨(eq z small (by have := hz.2; unfold A at this; omega)).mp hz.1.at_end,small⟩)
    let e := times (j:Int) d
    have eq (z) : shift (shift z (neg e)) e = z := by
      apply Prod.ext <;> simp only [shift,neg] <;> omega
    let y := shift w (neg e)
    have back : shift y e = w := eq w
    refine ⟨y,reach_unshift (inv.many j) ?_,?_⟩
    · change Reach V (shift x e) (shift y e)
      rw [back]; exact r.symm
    · have h := projection_shift Y y e
      rw [back,show projection Y e = _ from projection_sc Y (j:Int) d] at h
      have large := Int.mul_le_mul_of_nonneg_left (show 1 ≤ projection Y d from tail.pos)
        (Int.natCast_nonneg j)
      rw [Int.mul_one] at large
      apply Nat.lt_of_not_ge
      intro fail
      have sm : (projection Y y).natAbs ≤ radius Y * n := dot_bound Y y fail
      omega
  exact (strip_period inv (by intro e; have := tail.pos; simp [e,projection,O] at this)
    tail.tangent (det_swap (orthogonal_det (by intro e; have := tail.pos; simp [e,projection,O] at this)
      (det_nz tail.det) tail.tangent)) (B:=B) (fun _ hz => hz.2) wide).mono (fun _ h => h.1)

theorem Tail.box_eventual (tail : Tail P Q X Y d)
    (bound : ∀ z, BoxReach P X Y M z → (projection X z).natAbs ≤ B) (x : Site) :
    ∃ n : Nat, ∀ j ≥ n, BoxReach P X Y M (shift x (times (j : Nat) d)) ↔
      BoxReach P X Y M (shift x (times n d)) := by
  by_cases often : ∀ n : Nat, ∃ j ≥ n, BoxReach P X Y M (shift x (times (j : Nat) d))
  · obtain ⟨N,step⟩ := tail.copy (tail.box_loop bound often)
    obtain ⟨n,lo,base⟩ := often N
    refine ⟨n,fun j hj => ⟨fun _ => base,fun _ => ?_⟩⟩
    induction hj with
    | refl => exact base
    | @step j hj ih =>
      have path := step j (Nat.le_trans lo hj)
      rw [shift_assoc,shift_comm d] at path
      rw [Int.natCast_succ,times_add,times_one]
      exact ih.append path
  · obtain ⟨n,no⟩ := Classical.not_forall.mp often
    exact ⟨n,fun j hj => ⟨fun e => False.elim (no ⟨j,hj,e⟩),
      fun e => False.elim (no ⟨n,Nat.le_refl _,e⟩)⟩⟩

theorem Tail.of_eventual (det : determinant X Y ≠ 0) (orth : projection X d = 0)
    (pos : 0 < projection Y d)
    (event : ∀ x, ∃ n : Nat, ∀ j ≥ n, P (shift x (times (j : Nat) d)) ↔
      P (shift x (times n d))) : ∃ Q, Tail P Q X Y d := by
  let V (x) := ∃ n : Nat, ∀ j ≥ n, P (shift x (times (j : Nat) d))
  have inv : Alt.Trace.Invariant V d := by
    intro x
    have eq (k : Nat) : shift (shift x d) (times k d) = shift x (times (↑(k+1)) d) := by
      rw [shift_assoc,Int.natCast_succ,times_add,times_one,shift_comm d]
    constructor
    · rintro ⟨n,h⟩
      refine ⟨n+1,fun j hj => ?_⟩
      have := h (j-1) (by omega)
      rwa [eq,show j-1+1=j by omega] at this
    · rintro ⟨n,h⟩
      exact ⟨n,fun j hj => by rw [eq]; exact h _ (by omega)⟩
  refine ⟨V,det,orth,pos,inv,?_⟩
  intro B
  obtain ⟨_,T,fit⟩ := band_sync det orth pos B (fun _ x => P x ↔ V x) (by
    intro w
    obtain ⟨n,h⟩ := event w
    refine ⟨n,fun m hm j hj => ?_⟩
    rw [inv.many j,h _ (by omega)]
    constructor
    · exact fun e => ⟨n,fun i hi => (h i hi).mpr e⟩
    · rintro ⟨k,ok⟩
      exact (h (n+k) (by omega)).mp (ok _ (by omega)))
  exact ⟨T,fit⟩

theorem Tail.added (tail : Tail P Q X Y d)
    (bound : ∀ z, BoxReach P X Y M z → (projection X z).natAbs ≤ B) :
    ∃ W, Tail (fun x => P x ∧ ¬BoxReach P X Y M x) W X Y d := by
  obtain ⟨V,hV⟩ := Tail.of_eventual tail.det tail.tangent tail.pos (tail.box_eventual bound)
  exact ⟨_,tail.inter hV.compl⟩

#print axioms Tail.added

end Arena.Pinned
