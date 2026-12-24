import Arena.PointStripMax

/-!
The complement of the activation from the pins is a signed fort.
Full tails of that fort can be cut at arbitrary heights by intersecting
them there with the contact set of a slab witness.
-/
namespace Arena.Point

open Arena.Slope

def SimpleTail (T : Site → Prop) (Y : Site) : Prop :=
  Capped T Y ∨ ∃ K : Int, ∀ x, K ≤ projection Y x → T x

def UnboundedFire (c : Signed) (A : Site → Prop) (Y : Site) : Prop :=
  ∀ M : Int, ∃ z, Fire c A z ∧ M < projection Y z

variable {b c a : Field} {p q : Nat} {X Y z : Site} {xs : List (Site × Nat)}
    {H F g d : Signed} {m R L n K : Int} {T A U : Site → Prop}

theorem SideInfo.trim (s : SideInfo b p q X Y H)
    (plate : Plateau b Y s.F H m L) (quota : ∀ x, T x → SQuota (res b H) T x)
    (tail : SimpleTail T Y) (B : Int) :
    ∃ U : Site → Prop, (∀ x, U x → T x) ∧ (∀ x, T x → projection Y x ≤ B → U x) ∧
      (∀ x, U x → SQuota (res b H) U x) ∧ (0 < s.a → Capped U Y) := by
  rcases tail with cap|⟨D,full⟩
  · exact ⟨T,fun _ e => e,fun _ e _ => e,quota,fun _ => cap⟩
  let R := max (max B L) (D+radius Y)
  obtain ⟨g,phys,le,glue⟩ := plate.slabs (R+radius Y)
  let U (x : Site) := T x ∧ (projection Y x ≤ R ∨ g x = H x)
  refine ⟨U,fun _ h => h.1,fun x tx hx => ⟨tx,.inl (by unfold R; omega)⟩,?_,?_⟩
  · intro x hx
    by_cases small : projection Y x ≤ R
    · apply (quota x hx.1).mono
      intro y e ty
      refine ⟨ty,?_⟩
      by_cases low : projection Y y ≤ R
      · exact .inl low
      exact .inr (glue y (by unfold R at low; omega) (by have := projection_step Y e; omega))
    · have eq := hx.2.resolve_left small
      apply (signed_contact phys.1 0 (h:=H) (fun y => by have := le y; omega) x (by omega)).mono
      intro y e hit
      exact ⟨full _ (by have := projection_step Y e.symm; unfold R at small; omega),.inr (by omega)⟩
  · intro pos
    obtain ⟨D',top⟩ := phys.2
    obtain ⟨M,hM⟩ := s.low
    obtain ⟨J,hJ⟩ := s.coercive pos (D'+M)
    refine ⟨max (max R 0) J,?_⟩
    intro x hx
    rcases hx.2 with low|eq
    · omega
    by_cases hi : 0 ≤ projection Y x
    · have := hJ x ⟨hi,by have := top x; have := hM x; omega⟩
      omega
    omega

theorem SimpleTail.after (simple : SimpleTail T (neg Y))
    (sub : ∀ x, U x → T x) (near : ∀ x, T x → projection Y x ≤ R → U x) :
    SimpleTail U (neg Y) := by
  rcases simple with cap|⟨D,full⟩
  · exact .inl (cap.mono sub)
  refine .inr ⟨max D (-R),?_⟩
  intro x hx
  exact near x (full x (by omega)) (by rw [projection_neg] at hx; omega)

theorem no_simple_fort (env : Finite.PinnedEnvelope b (Finite.sources xs) a H)
    (s : SideInfo b p q X Y H) (t : SideInfo b p q X (neg Y) H)
    (one : Plateau b Y s.F H m L) (two : Plateau b (neg Y) t.F H n K)
    (avoid : ∀ x, T x → ¬ saturated xs a H x) (quota : ∀ x, T x → SQuota (res b H) T x)
    (above : SimpleTail T Y) (below : SimpleTail T (neg Y)) :
    ∀ z, ¬ T z := by
  intro z hz
  obtain ⟨U,sub,near,pay,cap⟩ := s.trim one quota above (projection Y z)
  obtain ⟨V,sub',back,good,floor⟩ := t.trim two pay (below.after sub near) (projection (neg Y) z)
  exact no_capped_fort env s t one two (fun x hx => avoid _ (sub _ (sub' _ hx)))
    good (fun pos => (cap pos).mono sub') floor z
    (back _ (near _ hz (Int.le_refl _)) (Int.le_refl _))

theorem tail_of_block (block : ¬ UnboundedFire d A Y) :
    SimpleTail (fun x => ¬ Fire d A x) Y := by
  obtain ⟨M,no⟩ := Classical.not_forall.mp block
  exact .inr ⟨M+1,fun x hx fire => no ⟨x,fire,by omega⟩⟩

theorem unbounded_of_simple (env : Finite.PinnedEnvelope b (Finite.sources xs) a H)
    (s : SideInfo b p q X Y H) (t : SideInfo b p q X (neg Y) H)
    (one : Plateau b Y s.F H m L) (two : Plateau b (neg Y) t.F H n K)
    (inc : ∀ x, saturated xs a H x → A x)
    (first : SimpleTail (fun x => ¬ Fire (res b H) A x) Y) :
    UnboundedFire (res b H) A (neg Y) := by
  apply Classical.byContradiction
  intro block
  have empty := no_simple_fort env s t one two
    (T:=fun x => ¬ Fire (res b H) A x)
    (fun x hx tight => hx (.seed (inc x tight)))
    (fun _ hx => Grow.out hx trivial) first (tail_of_block block)
  obtain ⟨M,no⟩ := Classical.not_forall.mp block
  obtain ⟨z,hz⟩ := unbounded_dot (det_nz (det_swap t.det)) M
  exact empty z (fun hit => no ⟨z,hit,hz⟩)

theorem first_fire (env : Finite.PinnedEnvelope b (Finite.sources xs) a H)
    (s : SideInfo b p q X Y H) (t : SideInfo b p q X (neg Y) H)
    (one : Plateau b Y s.F H m L) (two : Plateau b (neg Y) t.F H n K) :
    UnboundedFire (res b H) (saturated xs a H) Y ∨
    UnboundedFire (res b H) (saturated xs a H) (neg Y) := by
  by_cases up : UnboundedFire (res b H) (saturated xs a H) Y
  · exact .inl up
  exact .inr (unbounded_of_simple env s t one two (fun _ e => e) (tail_of_block up))

theorem second_fire (env : Finite.PinnedEnvelope b (Finite.sources xs) a H)
    (s : SideInfo b p q X Y H) (t : SideInfo b p q X (neg Y) H)
    (one : Plateau b Y s.F H m L) (two : Plateau b (neg Y) t.F H n K) (N : Int) :
    UnboundedFire (res b H) (fun x => saturated xs a H x ∨ N < projection Y x) (neg Y) := by
  apply unbounded_of_simple env s t one two (fun _ e => .inl e)
  exact .inl ⟨N,fun _ hx => Int.le_of_not_gt (fun e => hx (.seed (.inr e)))⟩

end Arena.Point
