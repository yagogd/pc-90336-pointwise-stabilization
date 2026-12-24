import Arena.PointStripPeak

/-!
Between two blocking contacts, lift *all* components of strict inequality
meeting a given longitudinal strip. The modification is bounded from
above even if it is infinitely long. This gives a single physical
competitor for a whole strip, a stronger fact than local equality.
-/
namespace Arena.Point

open Arena.Slope

structure Plateau (b : Field) (Y : Site) (F H : Signed) (m L : Int) : Prop where
  same : ∀ x, L ≤ projection Y x → H x = F x + m
  slabs : ∀ U : Int, ∃ g, Physical b g ∧ (∀ x, g x ≤ H x) ∧
    ∀ x, L ≤ projection Y x → projection Y x ≤ U → g x = H x

variable {b c a : Field} {p q r : Nat} {X Y z : Site} {xs : List (Site × Nat)}
    {H F g h : Signed} {m R L T U : Int}

theorem between_walls (env : Finite.PinnedEnvelope b (Finite.sources xs) a H)
    (phys : Physical b g) (le : ∀ x, g x ≤ H x) (ok : Good b F)
    (base : ∀ x ∈ Finite.sources xs, projection Y x ≤ R)
    (one : BelowWall Y F g m R L) (two : BelowWall Y F g m U T)
    (cap : ∃ K : Int, ∀ x, projection Y x ≤ T → F x ≤ K) :
    ∃ h, Physical b h ∧ (∀ x, h x ≤ H x) ∧
      ∀ x, L < projection Y x → projection Y x ≤ U → F x + m ≤ h x := by
  classical
  let A (x : Site) := ∃ y, L < projection Y y ∧ projection Y y ≤ U ∧
    Reach (fun z => g z < F z + m) y x
  let w (x : Site) := if A x then F x + m else g x
  have above (x : Site) : g x ≤ w x := by
    by_cases inA : A x
    · rw [show w x = F x + m from ite_eq_left inA]
      obtain ⟨_,_,_,path⟩ := inA
      exact Int.le_of_lt path.finish
    exact Int.le_of_eq (ite_eq_right inA).symm
  have good : Good b w := by
    intro x
    by_cases inA : A x
    · apply ((ok.plus m) x).lift (ite_eq_left inA)
      intro y e
      by_cases strict : g y < F y + m
      · have hit : A y := by
          obtain ⟨z,l,u,path⟩ := inA
          exact ⟨z,l,u,path.step e strict⟩
        exact Int.le_of_eq (ite_eq_left hit).symm
      exact Int.le_trans (Int.le_of_not_gt strict) (above y)
    exact (phys.1 x).lift (ite_eq_right inA) (fun y _ => above y)
  obtain ⟨K,hK⟩ := cap
  obtain ⟨B,hB⟩ := phys.2
  have bounded : Slope.Upper w := by
    refine ⟨max (K+m) B,?_⟩
    intro x
    unfold w
    split
    next hx =>
      obtain ⟨y,_,u,path⟩ := hx
      have := hK x (two y x path u)
      omega
    next => have := hB x; omega
  have hw : Physical b w := ⟨good,bounded⟩
  have pinned : Finite.Capped (Finite.sources xs) a w := by
    intro x hx
    have out : ¬ A x := by
      rintro ⟨y,l,_,path⟩
      exact Int.not_le_of_gt l (one x y path.symm (base x hx))
    rw [show w x = g x from ite_eq_right out]
    exact Int.le_trans (le x) (env.ceiling x hx)
  refine ⟨w,hw,env.major _ hw pinned,?_⟩
  intro x low high
  by_cases strict : g x < F x + m
  · have hit : A x := ⟨x,low,high,.base strict⟩
    exact Int.le_of_eq (ite_eq_left hit).symm
  exact Int.le_trans (Int.le_of_not_gt strict) (above x)

theorem SideInfo.plateau (s : SideInfo b p q X Y H)
    (env : Finite.PinnedEnvelope b (Finite.sources xs) a H) :
    ∃ m L, Plateau b Y s.F H m L := by
  obtain ⟨m,r,peak⟩ := s.peak
  let R : Int := (r + radius Y * Finite.sourceRadius xs : Nat)
  have large : (r:Int) ≤ R := by unfold R; omega
  have base (x : Site) (hx : x ∈ Finite.sources xs) : projection Y x ≤ R := by
    have := pin_projection xs Y x hx
    unfold R
    omega
  obtain ⟨L,g,hg,le,wall⟩ := s.wall env peak R large
  let M := max R (L+1)
  have slabs (U : Int) : ∃ h, Physical b h ∧ (∀ x, h x ≤ H x) ∧
      ∀ x, M ≤ projection Y x → projection Y x ≤ U → h x = H x ∧ H x = s.F x + m := by
    obtain ⟨T,k,hk,le',wall'⟩ := s.wall env peak (max U R) (by omega)
    have one : BelowWall Y s.F (fun x => max (g x) (k x)) m R L :=
      wall.mono (fun _ => Int.le_max_left ..)
    have two : BelowWall Y s.F (fun x => max (g x) (k x)) m (max U R) T :=
      wall'.mono (fun _ => Int.le_max_right ..)
    obtain ⟨B,hB⟩ := s.bounded T
    obtain ⟨h,hh,below,fit⟩ := between_walls env (hg.join hk)
      (fun x => Int.max_le.mpr ⟨le x,le' x⟩) s.phase.good base one two
      ⟨B,fun x hx => hB x (fun _ => hx)⟩
    refine ⟨h,hh,below,?_⟩
    intro x low high
    unfold M at low
    have := fit x (by omega) (by omega)
    have := below x
    have := peak.ceiling x (by unfold Side; omega)
    omega
  refine ⟨m,M,?_,?_⟩
  · intro x hx
    obtain ⟨_,_,_,fit⟩ := slabs (projection Y x)
    exact (fit x hx (Int.le_refl _)).2
  · intro U
    obtain ⟨h,hh,below,fit⟩ := slabs U
    exact ⟨h,hh,below,fun x l u => (fit x l u).1⟩

theorem Plateau.residual (plate : Plateau b Y F H m L) (phase : PhaseData b c p q F)
    (x : Site) (high : L + radius Y ≤ projection Y x) : res b H x = c x := by
  have eq (z : Site) (e : Adj x z) : H z = F z + m :=
    plate.same z (by have := projection_step Y e.symm; omega)
  rw [← phase.residual,res,res,plate.same x (by omega),eq _ (.inl rfl),
    eq _ (.inr (.inl rfl)),eq _ (.inr (.inr (.inl rfl))),eq _ (.inr (.inr (.inr rfl)))]
  omega

end Arena.Point
