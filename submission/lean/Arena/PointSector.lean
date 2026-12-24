import Arena.PointDecline

/-!
The four local descent arguments. For a double test a positive cost gives
coercivity directly. With zero cost the cylinder argument must supply Gap.
The latter requires no uniform longitudinal bound on a contact set.
-/
namespace Arena.Point

open Arena.Slope

variable {b c : Field} {f h : Signed} {p q D C A K r : Nat} {n x y z u X Y v : Site}
variable {V : Int} {Z : Zones} {dx dy : Bool}

def Gap (b : Field) (f : Signed) (Z : Zones) (X Y : Site) (D : Nat) : Prop :=
  ∃ d : Nat, ∀ h, Held b h → SlopeBound h D → ∀ r V, Ceiling Z f h r V →
    Capped (fun x => Contact Z f h r V x ∧ (r:Int)+d ≤ projection Y x) X

def AxisTest (b : Field) (f : Signed) (Z : Zones) (X Y u : Site) (D : Nat) (dual : Bool) : Prop :=
  if dual then Coercive Z f X ∨ Gap b f Z X Y D
  else 0 < projection Y u ∧ Coercive Z f Y

def CornerPremise (b : Field) (f : Signed) (X Y : Site) (D : Nat) : Prop :=
  determinant X Y ≠ 0 ∧ Lower (Cone X Y) f ∧
  ∃ (c : Field) (p q : Nat), PhaseData b c p q f ∧
    (ConePolar c X Y ∨ ∃ (u : Site) (dx dy : Bool), u ≠ O ∧
      0 ≤ projection X u ∧ 0 ≤ projection Y u ∧ Polar c u ∧
      (¬ ReverseOffer c p q X Y dx) ∧ (¬ ReverseOffer c p q Y X dy) ∧
      AxisTest b f (Cone X Y) X Y u D dx ∧ AxisTest b f (Cone X Y) Y X u D dy)

def SidePremise (b : Field) (f : Signed) (X Y : Site) : Prop :=
  determinant X Y ≠ 0 ∧ Lower (Side Y) f ∧
  ∃ (c : Field) (p q : Nat), PhaseData b c p q f ∧
    (SidePolar c Y ∨ ∃ u, 0 < projection Y u ∧ Polar c u ∧
      (¬ ReverseOffer c p q X Y false) ∧ (¬ ReverseOffer c p q (neg X) Y false) ∧
      Coercive (Side Y) f Y)

theorem AxisTest.control (test : AxisTest b f Z X Y u D dx)
    (nest : Nested Z) (polar : Polar c u) :
    ∃ d : Nat, ∀ t : Nat, d ≤ t → ∀ h, Held b h → SlopeBound h D →
      ∀ r V, Ceiling Z f h r V → Axis c (Contact Z f h r V) X Y dx ((r:Int)+t) := by
  cases dx with
  | false =>
    obtain ⟨pos,coer⟩ : 0 < projection Y u ∧ Coercive Z f Y := test
    refine ⟨0,fun _ _ h held _ r V _ => ⟨fun e => by contradiction,fun _ => ?_⟩⟩
    exact ⟨coer.contacts nest held.1.2 r V,polar _ pos⟩
  | true =>
    have cases' : Coercive Z f X ∨ Gap b f Z X Y D := test
    rcases cases' with co|⟨d,gap⟩
    · refine ⟨0,fun _ _ h held _ r V _ => ⟨fun _ => ?_,fun e => by contradiction⟩⟩
      exact (co.contacts nest held.1.2 r V).mono (fun x h => h.1)
    · refine ⟨d,fun t le h held hs r V top => ⟨fun _ => ?_,fun e => by contradiction⟩⟩
      apply (gap h held hs r V top).mono
      rintro x ⟨hx,hi⟩
      exact ⟨hx,by omega⟩

theorem SeedBox.near {d r K : Nat} (seed : SeedBox X Y ((r:Int)+d) ((r:Int)+d+K) x) :
    NearBox X Y (r+(d+K)) x := by
  unfold SeedBox at seed
  unfold NearBox
  omega

theorem zero_push (phase : PhaseData b c p q f) (det : determinant X Y ≠ 0)
    (polar : ConePolar c X Y) (D : Nat) : PushBack b f (Cone X Y) X Y D := by
  obtain ⟨C,K,move⟩ := zero_corner_contact phase.hp phase.hq phase.stable phase.per det polar
  refine ⟨C,K,?_⟩
  intro h held _ r V ceil z deep hit
  have q := phase.corner_quota held.1.1 ceil
  obtain ⟨x,hx,seed⟩ := move r _ q z hit (by have := deep.1; omega) (by have := deep.2; omega)
  refine ⟨x,hx,?_⟩
  unfold SeedBox at seed
  unfold NearBox
  omega

theorem zero_side_push (phase : PhaseData b c p q f) (det : determinant X Y ≠ 0)
    (polar : SidePolar c Y) (D : Nat) : PushBack b f (Side Y) X Y D := by
  obtain ⟨C,K,move⟩ := zero_side_contact phase.hp phase.hq phase.stable phase.per det polar
  refine ⟨C,K,?_⟩
  intro h held _ r V ceil z deep hit
  have q := phase.side_quota held.1.1 ceil
  obtain ⟨x,hx,l,k,e,d⟩ := move r _ q z hit (by unfold Side at deep; omega)
  exact ⟨x,hx,by unfold NearBox; omega⟩

theorem corner_push (phase : PhaseData b c p q f) (det : determinant X Y ≠ 0)
    (ne : u ≠ O) (nx : 0 ≤ projection X u) (ny : 0 ≤ projection Y u) (polar : Polar c u)
    (blockX : ¬ ReverseOffer c p q X Y dx) (blockY : ¬ ReverseOffer c p q Y X dy)
    (testX : AxisTest b f (Cone X Y) X Y u D dx)
    (testY : AxisTest b f (Cone X Y) Y X u D dy) :
    PushBack b f (Cone X Y) X Y D := by
  obtain ⟨a,xa⟩ := testX.control (cone_nested X Y) polar
  obtain ⟨g,ya⟩ := testY.control (cone_nested X Y) polar
  obtain ⟨K,place⟩ := polar_positive phase.hp phase.hq phase.stable phase.per det ne nx ny polar
  let d := a+g+radius X+radius Y
  let C := d+K+radius X+armBudget p q X+1+armBudget p q Y
  have mx : (radius X : Int) ≤ d := by unfold d; omega
  have my : (radius Y : Int) ≤ d := by unfold d; omega
  refine ⟨C,d+K,?_⟩
  intro h held slope r V ceil z deep hit
  have quota := phase.corner_quota held.1.1 ceil
  apply Classical.byContradiction
  intro no
  have exit := (place ((r:Int)+d) (Contact (Cone X Y) f h r V)
    (fun x hi h' hx => quota x hx (by omega) (by omega))
    (fun x e hx => no ⟨_,hx,e.near⟩)).1
  have xbound := xa d (by unfold d; omega) h held slope r V ceil
  have ybound := ya d (by unfold d; omega) h held slope r V ceil
  unfold Cone at deep
  apply corner_exclusion phase.stable phase.per phase.hp phase.hq det blockX blockY
      xbound ybound quota mx my exit (by omega) _ _ hit <;> unfold C at deep <;> omega

private theorem forward_side_push (phase : PhaseData b c p q f) (det : determinant X Y ≠ 0)
    (nx : 0 ≤ projection X u) (ny : 0 < projection Y u) (polar : Polar c u)
    (block : ¬ ReverseOffer c p q X Y false)
    (block' : ¬ ReverseOffer c p q (neg X) Y false) (co : Coercive (Side Y) f Y) (D : Nat) :
    PushBack b f (Side Y) X Y D := by
  have ne : u ≠ O := by intro e; simp [e,projection,O] at ny
  obtain ⟨K,place⟩ := polar_positive phase.hp phase.hq phase.stable phase.per det ne nx
    (Int.le_of_lt ny) polar
  let d := radius Y
  let C := d+K+1+armBudget p q Y
  refine ⟨C,d+K,?_⟩
  intro h held _ r V ceil z deep hit
  have quota := phase.side_quota held.1.1 ceil
  apply Classical.byContradiction
  intro no
  have exit := (place ((r:Int)+d) (Contact (Side Y) f h r V)
    (fun x _ h' hx => quota x hx (by unfold d at *; omega))
    (fun x e hx => no ⟨_,hx,e.near⟩)).2 ny
  have cap := co.contacts (side_nested Y) held.1.2 r V
  apply side_exclusion phase.per phase.hp phase.hq det block block' quota cap exit (by omega) _ hit
  unfold Side C at deep
  omega

theorem side_push (phase : PhaseData b c p q f) (det : determinant X Y ≠ 0)
    (ny : 0 < projection Y u) (polar : Polar c u)
    (block : ¬ ReverseOffer c p q X Y false)
    (block' : ¬ ReverseOffer c p q (neg X) Y false) (co : Coercive (Side Y) f Y) (D : Nat) :
    PushBack b f (Side Y) X Y D := by
  by_cases positive : 0 ≤ projection X u
  · exact forward_side_push phase det positive ny polar block block' co D
  · have rx : 0 ≤ projection (neg X) u := by rw [projection_neg]; omega
    have rb : ¬ ReverseOffer c p q (neg (neg X)) Y false := by
      rw [show neg (neg X) = X by simp [neg]]
      exact block
    obtain ⟨C,K,send⟩ := forward_side_push phase (neg_swap det) rx ny polar block' rb co D
    refine ⟨C,K,?_⟩
    intro h held slope r V ceil z deep hit
    obtain ⟨x,hx,e⟩ := send h held slope r V ceil z deep hit
    exact ⟨x,hx,by simpa only [NearBox,projection_neg,Int.natAbs_neg] using e⟩

/-- One-step descent without assuming existence of either the true
polygon or a universal bound on physical gradients. -/
theorem CornerPremise.decline (data : CornerPremise b f X Y D) : Decline b f X Y D := by
  obtain ⟨det,lower,c,p,q,phase,g⟩ := data
  have push : PushBack b f (Cone X Y) X Y D := by
    rcases g with polar|⟨u,dx,dy,ne,nx,ny,polar,bx,by',tx,ty⟩
    · exact zero_push phase det polar D
    · exact corner_push phase det ne nx ny polar bx by' tx ty
  exact push.decay det (cone_nested X Y) lower

theorem SidePremise.decline (data : SidePremise b f X Y) (D : Nat) : SideDecline b f Y D := by
  obtain ⟨det,lower,c,p,q,phase,g⟩ := data
  have push : PushBack b f (Side Y) X Y D := by
    rcases g with polar|⟨u,ny,polar,block,block',co⟩
    · exact zero_side_push phase det polar D
    · exact side_push phase det ny polar block block' co D
  exact push.decay det (side_nested Y) lower

/-- Iterated descent with the same constants for every tested field. -/
theorem Decline.iterate (h : Decline b f X Y D) :
    ∃ C A : Nat, 0 < C ∧ 0 < A ∧ ∀ g, Held b g → SlopeBound g D →
      ∀ V, Ceiling (Cone X Y) f g 0 V →
      ∀ r, Ceiling (Cone X Y) f g r (max (V-((r/C:Nat):Int)) ((A*(r+1):Nat):Int)) :=
  Decay.iterate h (cone_nested X Y)

theorem SideDecline.iterate (h : SideDecline b f Y D) :
    ∃ C A : Nat, 0 < C ∧ 0 < A ∧ ∀ g, Held b g → SlopeBound g D →
      ∀ V, Ceiling (Side Y) f g 0 V →
      ∀ r, Ceiling (Side Y) f g r (max (V-((r/C:Nat):Int)) ((A*(r+1):Nat):Int)) :=
  Decay.iterate h (side_nested Y)

end Arena.Point
