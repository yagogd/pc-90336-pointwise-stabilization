import Arena.PointStripShift

/-!
For a genuine segment the signed residual of the pinned extremal
function admits two ordered escape tests and a central strip test.
Combining with the unrestricted soundness direction gives the exact
negative pin certificate for this case of PC-90336.
-/
namespace Arena.Point

open Arena.Slope

variable {b c a : Field} {p q D r : Nat} {X Y z : Site} {xs : List (Site × Nat)}
    {H F g d : Signed} {m R L n K : Int} {T A U : Site → Prop} {V : List Site}

theorem SideInfo.test (s : SideInfo b p q X Y H)
    (plate : Plateau b Y s.F H m L) (high : L + radius Y ≤ (r:Int))
    (mem : liftSlope p q s.v ∈ V) :
    EndTest (res b H) V X Y p q r s.c := by
  refine ⟨s.phase.stable,s.phase.per,fun x hx =>
    plate.residual s.phase x (Int.le_trans high hx),?_⟩
  by_cases pos : 0 < s.a
  · obtain ⟨_,_,_,one,two⟩ := s.pos pos
    exact .inr ⟨⟨s.a,pos,by rwa [← s.rate]⟩,one,two⟩
  exact .inl (s.zero (by omega))

theorem SideInfo.shoot (s : SideInfo b p q X Y H)
    (plate : Plateau b Y s.F H m L) (bound : ∀ x, A x → projection Y x ≤ R)
    (up : UnboundedFire (res b H) A Y) : Shoots (res b H) A Y := by
  obtain ⟨u,hu,pol⟩ := s.direction
  exact shoots_of_reach (r:=max (R+1) (L+radius Y)) s.phase.hp s.phase.hq s.phase.per
    s.phase.stable (fun x hx => plate.residual s.phase x (by omega)) pol hu
    (fun x hx => by have := bound x hx; omega) up

theorem strip_ordered (env : Finite.PinnedEnvelope b (Finite.sources xs) a H)
    (s : SideInfo b p q X Y H) (t : SideInfo b p q X (neg Y) H) (per : Axial b p q)
    (up : UnboundedFire (res b H) (saturated xs a H) Y) :
    Finite.Shape (stripSlopes s t) (p*q) H ∧
      StripReady (res b H) (saturated xs a H) (stripSlopes s t) := by
  obtain ⟨m,L,one⟩ := s.plateau env
  obtain ⟨n,K,two⟩ := t.plateau env
  have shape := strip_shape env s t per one two
  let r := L.natAbs + K.natAbs + radius Y + radius Y * Finite.sourceRadius xs
  have base (x : Site) (hx : saturated xs a H x) : (projection Y x).natAbs ≤ r :=
    Nat.le_trans (pin_projection xs Y x hx.1) (Nat.le_add_left ..)
  have hp := s.phase.hp
  have hq := s.phase.hq
  let N := stripCap p q r Y
  refine ⟨shape,X,Y,p,q,r,s.c,t.c,hp,hq,s.det,base,
    s.test one (by unfold r; omega) List.mem_cons_self,
    t.test two (by rw [negative_radius]; unfold r; omega) (.tail _ List.mem_cons_self),
    s.shoot (R:=r) one (fun x hx => by have := base x hx; omega) up,
    t.shoot (R:=r) two ?_ (second_fire env s t one two N),?_⟩
  · intro x hx
    rw [projection_neg]
    rcases hx with hx|hx
    · have := base x hx; omega
    · omega
  · apply coverStrip_exists s.det
      ⟨(radius X * Finite.sourceRadius xs : Nat),fun x hx =>
        Int.ofNat_le.mpr (pin_projection xs X x hx.1)⟩
      (shape_shift hp hq per shape s.det N) (shape_shift hp hq per shape (neg_swap s.det) N)
    intro T avoid quota band
    apply no_capped_fort env s t one two avoid quota
    · intro _
      exact ⟨N,fun x tx => by have := band x tx; omega⟩
    · intro _
      exact ⟨N,fun x tx => by rw [projection_neg]; have := band x tx; omega⟩

theorem strip_ready (env : Finite.PinnedEnvelope b (Finite.sources xs) a H)
    (u : Setting b p q D d) (thin : ¬ HasArea b p q)
    (nonzero : ∃ v, Linked b p q v ∧ v ≠ O) :
    ∃ V, Finite.Shape V (p*q) H ∧ StripReady (res b H) (saturated xs a H) V := by
  obtain ⟨X,Y,⟨s⟩,⟨t⟩⟩ := strip_sides env u thin nonzero
  obtain ⟨_,_,one⟩ := s.plateau env
  obtain ⟨_,_,two⟩ := t.plateau env
  rcases first_fire env s t one two with up|down
  · exact ⟨_,strip_ordered env s t u.per up⟩
  · have rev : SideInfo b p q X (neg (neg Y)) H := by rw [show neg (neg Y) = Y by simp [neg]]; exact s
    exact ⟨_,strip_ordered env t rev u.per down⟩

theorem StripNo.complete (u : Setting b p q D d) (thin : ¬ HasArea b p q)
    (nonzero : ∃ v, Linked b p q v ∧ v ≠ O) (no : ¬ Finite.PinPossible b xs a) :
    StripNo b xs a := by
  obtain ⟨H,env⟩ := Finite.capped_envelope u.stable u.grad (Finite.origin_pin xs) a
  obtain ⟨V,shape,cert⟩ := strip_ready env u thin nonzero
  exact ⟨V,_,H,shape,env.ceiling,fun pass => no (env.possible_iff.mpr pass),cert⟩

theorem strip_iff (u : Setting b p q D d) (thin : ¬ HasArea b p q)
    (nonzero : ∃ v, Linked b p q v ∧ v ≠ O) :
    StripNo b xs a ↔ ¬ Finite.PinPossible b xs a :=
  ⟨StripNo.sound,StripNo.complete u thin nonzero⟩

#print axioms strip_iff

end Arena.Point
