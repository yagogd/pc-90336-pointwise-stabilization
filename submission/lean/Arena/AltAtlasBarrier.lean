import Arena.PointZero

/-! A cofinal set meeting the local fort quotas in a polar sector
confines every disjoint path starting deep in the sector. Only the two
lower sides are needed. The far ends are chosen after seeing the path. -/
namespace Arena.Alt
open Arena.Point

variable {b : Field} {X Y x y z s t : Site} {P Q : Site → Prop}
    {r T : Int} {A B C : Nat}

def Deep (P : Site → Prop) (X Y : Site) : Prop :=
  ∀ M : Int, ∃ z, P z ∧ M ≤ projection X z ∧ M ≤ projection Y z

theorem Deep.symm (h : Deep P X Y) : Deep P Y X := by
  intro M
  obtain ⟨z,a,c,d⟩ := h M
  exact ⟨z,a,d,c⟩

def Rail (P : Site → Prop) (X Y : Site) (r : Int) (C : Nat) : Prop :=
  ∀ T : Int, r+C ≤ T → ∀ M : Int, ∃ R : Site → Prop, ∃ a d, Reach R a d ∧
    projection X a < T-radius X ∧ M ≤ projection X d ∧
    ∀ z, R z → P z ∧ T ≤ projection Y z ∧ projection Y z ≤ T+C

theorem rail_of_deep (xstep : StripAll b (neg X) Y) (ystep : StripAll b (neg Y) X)
    (quota : InnerQuota b P X Y r) (deep : Deep P X Y) : ∃ C, Rail P X Y r C := by
  obtain ⟨A,hx⟩ := xstep
  obtain ⟨B,hy⟩ := ystep
  let C := 2*A+2*radius X+3*radius Y+2
  refine ⟨C,?_⟩
  intro T high M
  let t := T + A + radius Y
  let l := T - 2*radius X - 1
  obtain ⟨z,pz,zx,zy⟩ := deep (max M t + B)
  obtain ⟨d,pd,low,top,dx,_⟩ := pull_contact (hy z) t pz (by omega) (by
    intro w pw yb xb _
    apply quota _ pw
    · unfold t at *
      omega
    · unfold t at *
      omega)
  let R (w : Site) := P w ∧ T ≤ projection Y w ∧ projection Y w ≤ T+C
  have rd : R d := by
    refine ⟨pd,?_⟩
    unfold t C at *
    omega
  have start : Reach R d d := .base rd
  obtain ⟨a,walk,_,left,_⟩ := pull_contact (hx d) l start (by unfold t l at *; omega) (by
    intro w reach xb yl yh
    have lowX : r + radius X ≤ projection X w := by unfold l C at *; omega
    have lowY : r + radius Y ≤ projection Y w := by unfold t at *; omega
    apply (quota _ reach.finish.1 lowX lowY).mono
    intro v e pv
    refine reach.step e ⟨pv,?_⟩
    have := projection_step Y e
    have := projection_step Y e.symm
    unfold C t at *
    omega)
  exact ⟨R,a,d,walk.symm,by unfold l at left; omega,by omega,fun _ e => e⟩

theorem Rail.stay (h : Rail P X Y r C) (det : determinant X Y ≠ 0)
    (high : r+C ≤ T) (deep : T+C < projection Y s) (apart : ∀ z, P z → Q z → False)
    (path : Reach (fun z => Q z ∧ T-radius X ≤ projection X z) s t) :
    T ≤ projection Y t := by
  apply Int.le_of_not_gt
  intro small
  obtain ⟨M,walk⟩ := Planar.finite_path path X Y
  obtain ⟨R,a,d,arc,first,last,shelf⟩ := h T high M
  have flip := det_swap (neg_swap (det_swap det))
  obtain ⟨z,hz,hq⟩ := Planar.barrier flip arc walk (by
    intro z hz
    right
    rw [projection_neg,projection_neg]
    have := (shelf z hz).2
    omega) (by
    right
    intro z hz
    rw [projection_neg,projection_neg]
    have := (shelf z hz).2
    omega) (fun z hz => Int.lt_of_lt_of_le first hz.1.2)
      (Or.inr fun z hz => Int.le_trans hz.2.1 last)
  exact apart z (shelf z hz).1 hq.1.1

theorem trap_path (xstep : StripAll b (neg X) Y) (ystep : StripAll b (neg Y) X)
    (det : determinant X Y ≠ 0) (quota : InnerQuota b P X Y r) (deep : Deep P X Y)
    (apart : ∀ z, P z → Q z → False) :
    ∃ U : Int, ∀ s t, U ≤ projection X s → U ≤ projection Y s →
      Reach Q s t → r ≤ projection X t ∧ r ≤ projection Y t := by
  obtain ⟨A,ax⟩ := rail_of_deep xstep ystep quota deep
  obtain ⟨B,ay⟩ := rail_of_deep ystep xstep quota.symm deep.symm
  let T := r+A+B
  refine ⟨T+A+B+1,?_⟩
  intro s t sx sy path
  have lo : r ≤ T := by unfold T; omega
  let R (z : Site) := Q z ∧ T ≤ projection X z ∧ T ≤ projection Y z
  have claim : Reach R s t := by
    induction path with
    | base start => exact .base ⟨start,by omega,by omega⟩
    | @step u v _ e hv ih =>
      apply ih.step e
      refine ⟨hv,?_,?_⟩
      · apply ay.stay (s := s) (T := T) (det_swap det) (by unfold T; omega) (by omega) apart
        refine Reach.step ?_ e ⟨hv,by have := ih.finish.2.2; have := projection_step Y e.symm; omega⟩
        exact ih.mono (fun _ hz => ⟨hz.1,by have := hz.2.2; omega⟩)
      · apply ax.stay (s := s) (T := T) det (by unfold T; omega) (by omega) apart
        refine Reach.step ?_ e ⟨hv,by have := ih.finish.2.1; have := projection_step X e.symm; omega⟩
        exact ih.mono (fun _ hz => ⟨hz.1,by have := hz.2.1; omega⟩)
  exact ⟨Int.le_trans lo claim.finish.2.1,Int.le_trans lo claim.finish.2.2⟩

end Arena.Alt
