import Arena.PinEnds

/-! Direct rigidity of the pinned extremal field on a deep vertex
cone. Neither a stopping test for successive rounds nor a computation
of the attained integer offset is needed here. -/
namespace Arena.Pinned
open Arena.Slope Arena.Point

variable {b c a : Field} {xs : List (Site × Nat)} {H g h f : Signed}
  {p q D J : Nat} {X Y z : Site} {i j A k m : Int}

theorem nohalf_recurrent (no : ¬HalfFort c X) : Recurrent c := by
  intro F fort r
  apply Classical.byContradiction
  intro fail
  apply no
  refine ⟨F,-(radius X * r : Nat),fort,fun x hx => ?_⟩
  have b : radius x ≤ r := Nat.le_of_not_gt (fun e => fail ⟨x,hx,e⟩)
  have := show (projection X x).natAbs ≤ radius X * r from dot_bound X x b
  omega

theorem origin_arm (env : Finite.PinnedEnvelope b (Finite.sources xs) a H)
    (peak : Peak H f m X Y) (hd : GradientBound b D) (sf : SlopeBound f J)
    (phase : PhaseData b c p q f) (det : determinant X Y ≠ 0)
    (polar : ConePolar c X Y) (i : Int) :
    Extend H f m X Y i := by
  obtain ⟨u,hx,hy⟩ := axis_dir det
  have no := polar u (Int.le_of_lt hx) (Int.le_of_eq hy.symm) X hx
  have no' : ¬FullFront c X := fun ⟨F,L,_,fort,low,_⟩ => no ⟨F,L,fort,low⟩
  obtain ⟨B,hB⟩ := polar.horizontal phase.hp phase.hq phase.stable phase.per det
  intro A
  obtain ⟨L,cut⟩ := trap_ceiling phase (nohalf_recurrent no) env.localize.good det
    (env.localize.slope hd) sf peak no' i A
  refine ⟨max (max L A + radius Y + B) i,fun z hit hz => ?_⟩
  unfold depth at hz
  apply Classical.byContradiction
  intro fail
  let T := Trap (Crest H f m) X Y i A
  have root : T z := ⟨⟨by unfold Crest; omega,by omega⟩,
    fun t r => Int.lt_of_not_ge (fun e => fail ⟨t,r,e⟩)⟩
  have pay (w : Site) (hw : T w) (_ : i - radius X + radius X ≤ projection X w)
      (lo : -(B:Int) ≤ projection Y w - projection Y z)
      (_ : projection Y w - projection Y z ≤ B) : Quota c T w := by
    have eq := Int.le_antisymm (cut w hw (by omega)) hw.1.1
    apply contact_quota phase env.localize.good eq
    intro x e
    have := projection_step Y e.symm
    by_cases c' : m ≤ H x - f x
    · have h : T x := hw.next e c' (by omega)
      exact ⟨cut x h (by omega),fun _ => h⟩
    · exact ⟨by omega,fun he => False.elim (by omega)⟩
  obtain ⟨x,hx,_,lt,_⟩ := pull_contact (hB z) (i-radius X) root (by omega) pay
  have := hx.far
  omega

theorem rigid_peak (env : Finite.PinnedEnvelope b (Finite.sources xs) a H)
    (peak : Peak H f m X Y) (hd : GradientBound b D) (sf : SlopeBound f J)
    (pre : CornerPremise b f X Y D)
    (inside : Inside H f m X Y i j) (lower : ∃ z, ∀ x, z ≤ H x - f x) :
    Fixed H f m X Y := by
  obtain ⟨det,_,c,p,q,phase,polar|⟨u,dx,dy,ne,nx,ny,polar,bx,by',tx,ty⟩⟩ := pre
  · have one := origin_arm env peak hd sf phase det polar i
    have two := origin_arm env peak.swap hd sf phase (det_swap det) polar.symm j
    exact protect_plain env phase.good det inside peak (extend_arcs one two peak)
  · have one := upper_arm env peak hd sf phase det polar bx tx ty
    rw [cone_swap] at tx ty
    have two := upper_arm env peak.swap hd sf phase (det_swap det) polar by' ty tx
    exact protect_corner env peak phase det inside lower ne nx ny polar one two

theorem rigid (env : Finite.PinnedEnvelope b (Finite.sources xs) a H)
    (hd : GradientBound b D) (sf : SlopeBound f J) (pre : CornerPremise b f X Y D)
    (outside : ∀ m, ∃ i j, Inside H f m X Y i j)
    (lower : ∃ z, ∀ x, z ≤ H x - f x)
    (upper : ∃ z, ∀ x, Cone X Y 0 x → H x - f x ≤ z) :
    ∃ m, Fixed H f m X Y := by
  obtain ⟨B,hB⟩ := upper
  obtain ⟨m,hit,ceil⟩ := deep_max (g:=fun x => H x - f x) (m:=B) pre.1
    (fun x hx => hB x (by unfold depth at hx; unfold Cone; omega)) lower.choose_spec
  obtain ⟨i,j,inside⟩ := outside m
  exact ⟨m,rigid_peak env ⟨hit,ceil⟩ hd sf pre inside lower⟩

#print axioms rigid

end Arena.Pinned
