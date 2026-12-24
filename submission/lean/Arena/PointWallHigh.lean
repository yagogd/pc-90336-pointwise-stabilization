import Arena.PointWallStable

/-! Away from the prescribed tangent strip the whole high-side
equality set is added, except on a disk depending on the competitor.
The width of the strip does not depend on that competitor. -/
namespace Arena.Pinned

open Arena.Slope Arena.Point Arena.Alt.Trace

variable {b : Field} {H f h : Signed} {P Q : Site → Prop}
  {X Y z : Site} {i j M L A K m : Int} {d R J : Nat}

theorem box_climb (cap : Capped (BoxReach P X Y M) X)
    (nx : X ≠ O) (top : ∀ x, K ≤ projection X x → A ≤ projection Y x → P x) :
    ∃ B : Int, ∀ x, K ≤ projection X x → B ≤ projection Y x → ¬BoxReach P X Y M x := by
  obtain ⟨B,hB⟩ := cap
  obtain ⟨v,e,pos⟩ := ascending nx
  have move (n : Nat) (x) (bx : BoxReach P X Y M x) (hx : K ≤ projection X x)
      (hy : A+(n*radius Y : Nat) ≤ projection Y x) : projection X x + n ≤ B := by
    induction n generalizing x with
    | zero => have := hB _ bx; omega
    | succ n ih =>
      have a := adjacent_step e x
      have up : K ≤ projection X (shift x v) := by rw [projection_shift]; omega
      have high : A+(n*radius Y : Nat) ≤ projection Y (shift x v) := by
        rw [Nat.succ_mul] at hy
        have := projection_step Y a.symm
        omega
      have := ih _ (bx.step a (top _ up (by omega))) up high
      rw [projection_shift] at this
      omega
  let n := (B-K).toNat + 1
  refine ⟨A+(n*radius Y : Nat),fun x hx hy bx => ?_⟩
  have := move n x bx hx hy
  unfold n at this
  omega

theorem Raised.box_bound (add : Raised H h f m X Y i j M (Added H h f m X Y M)) :
    Capped (BoxReach (fun w => max (H w) (h w) ≤ f w + m) X Y M) X :=
  add.cap.mono (fun _ hx => ⟨hx.at_end,fun e => e.2 hx⟩)

theorem WallData.peak_free (data : WallData H f m X Y i j M L R d)
    (add : Raised H h f m X Y i j M (Added H h f m X Y M))
    (det : determinant X Y ≠ 0)
    (jump : JumpCaps b f Y X d) (physical : Physical b h)
    (le : ∀ x, h x ≤ H x+1) :
    ∃ B : Int, ∀ x, (R:Int)+d ≤ projection X x → B ≤ projection Y x →
      Added H h f m X Y M x := by
  have cut : Ceiling (Cone Y X) f h R (m+1) := by
    intro x hx
    have := data.flat _ (And.symm hx)
    have := le x
    omega
  obtain ⟨A,hA⟩ := jump h physical _ _ cut
  let P (x) := max (H x) (h x) ≤ f x + m
  have top (x) (hx : (R:Int)+d ≤ projection X x) (hy : max (R:Int) (A+1) ≤ projection Y x) :
      P x := by
    have c : Cone Y X R x := ⟨by omega,by omega⟩
    have := data.flat _ (And.symm c)
    have := cut x c
    have miss : h x - f x ≠ m+1 := fun e => by
      have := hA _ ⟨⟨c,e⟩,hx⟩; omega
    unfold P
    omega
  obtain ⟨B,free⟩ := box_climb add.box_bound (det_nz det) top
  exact ⟨max B (max (R:Int) (A+1)),fun x hx hy => ⟨top _ hx (by omega),free _ hx (by omega)⟩⟩

theorem WallData.right_equiv (data : WallData H f m X Y i j M L R d)
    (add : Raised H h f m X Y i j M (Added H h f m X Y M))
    (det : determinant X Y ≠ 0) (cost : Coercive (Cone X Y) f X)
    (jump : JumpCaps b f Y X d) (sf : SlopeBound f J) (physical : Physical b h)
    (le : ∀ x, h x ≤ H x+1) :
    Exterior (fun x => (R:Int)+d ≤ projection X x →
      (Added H h f m X Y M x ↔ H x = f x + m)) := by
  obtain ⟨B,free⟩ := data.peak_free add det jump physical le
  obtain ⟨K,bad⟩ := add.box_bound
  obtain ⟨N,hN⟩ := physical.2
  rw [cone_swap] at cost
  obtain ⟨S,hS⟩ := cost_shift cost (det_swap det) sf j 0 (N-m)
  let W := K.natAbs+S.natAbs+B.natAbs+j.natAbs
  refine ⟨(radius X+radius Y)*W,fun x hx tx => ⟨fun a => (add.exact _ a).1,fun e => ?_⟩⟩
  by_cases high : B ≤ projection Y x
  · exact free _ tx high
  have lower := (data.inside x (by omega)).2
  have right : max K S < projection X x := by
    apply Int.lt_of_not_ge
    intro small
    apply Nat.not_le_of_lt hx
    exact NearBox.radius_bound det (by unfold NearBox W; omega)
  have miss : N-m < f x := Int.lt_of_not_ge (fun a =>
    Int.not_le_of_gt (show S < projection X x by omega) (hS _ ⟨by omega,by omega,a⟩))
  exact ⟨by have := hN x; omega,fun r => by have := bad x r; omega⟩

#print axioms WallData.right_equiv

end Arena.Pinned
