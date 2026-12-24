import Arena.PinLocalBurn

/-! A finite obstruction to any finite set of missing mandatory bits.
There is no cone promise in the soundness statement. -/
namespace Arena.Exterior
open Arena.Point Arena.Slope

def Escape (c : Signed) (A B E : Set) : Prop :=
  ∃ L X Y r, Run c A B E L ∧
    Shoots (coneTable (guard c B) X Y r) (fun x => x ∈ L) X

def Chamber (c : Signed) (A B : Set) (X Y : Site) : Prop :=
  determinant X Y ≠ 0 ∧ ∃ (b : Field) (p q : Nat) (u : Site) (r : Int),
    0 < p ∧ 0 < q ∧ Axial b p q ∧ Stable b ∧ Polar b u ∧ u ≠ O ∧
    0 ≤ projection X u ∧ 0 ≤ projection Y u ∧
    ∀ x, r < projection X x → r < projection Y x → B x ∧ ¬ A x ∧ c x = b x

variable {c d : Signed} {A B E T F : Set} {P Q L : List Site} {x y X Y : Site} {r M : Int}

theorem Escape.sound (shot : Escape c A B E) : ¬ Change c A B E := by
  obtain ⟨L,X,Y,r,run,fire⟩ := shot
  rintro ⟨T,_,leg,⟨R,eq⟩,pay⟩
  obtain ⟨z,fz,hz⟩ := fire.high (radius X * R : Nat)
  have burned : Burn c A B E z := by
    apply Burn.fire (fun x hx => ⟨L,run,hx⟩) _ fz
    intro w
    unfold coneTable; split
    · exact guard_value c B w
    · exact .inl (Int.le_refl _)
  have large : R < radius z := by
    apply Nat.lt_of_not_ge
    intro lo
    have le : (projection X z).natAbs ≤ radius X * R := dot_bound X z lo
    omega
  exact Burn.avoid leg (fun w h _ => pay w h) ((eq z large).mpr burned.base) burned

theorem escape_of_shot (base : ∀ x, F x → Burn c A B E x)
    (shot : ConeShot (guard c B) F X Y r M) : Escape c A B E := by
  obtain ⟨P,v,j,init,pump⟩ := shot
  have seeds (x) (hx : x ∈ P) : Burn c A B E x :=
    Burn.fire base (guard_value c B) (init _ hx).1
  obtain ⟨L,run,sub⟩ := Burn.cover seeds
  exact ⟨L,X,Y,r,run,j,v,P,pump.rise,pump.period,fun _ e => .seed (sub e),
    pump.step,pump.nonempty⟩

theorem Chamber.escape (h : Chamber c A B X Y) (deep : Deep (Burn c A B E) X Y) :
    Escape c A B E := by
  obtain ⟨det,b,p,q,u,k,hp,hq,per,hb,pol,ne,nx,ny,eq⟩ := h
  let r : Int := k + radius X + radius Y
  let F := Frontier (Burn c A B E) X Y r
  have inside (v) (vx : r < projection X v) (vy : r < projection Y v)
      (z) (e : z = v ∨ Adj v z) : B z ∧ ¬ A z := by
    have : k < projection X z ∧ k < projection Y z := by
      rcases e with rfl|e
      · unfold r at *; omega
      · have := projection_step X e.symm
        have := projection_step Y e.symm
        unfold r at *; omega
    exact ⟨(eq z this.1 this.2).1,(eq z this.1 this.2).2.1⟩
  have match' (z) (hx : k < projection X z) (hy : k < projection Y z) :
      guard c B z = b z := by
    rw [guard,ite_eq_left (eq z hx hy).1,(eq z hx hy).2.2]
  have far : DeepFire (guard c B) F X Y := by
    intro I
    obtain ⟨x,⟨L,run,e⟩,hx,hy⟩ := deep I
    exact ⟨x,run.local_fire inside x e,hx,hy⟩
  obtain ⟨M,shot|shot⟩ := coneShot_either hp hq per hb det match' pol ne nx ny
    (R:=r) (fun _ hx => hx.2) far
  · exact escape_of_shot (fun _ h => h.1) shot
  · exact escape_of_shot (fun _ h => h.1) shot

#print axioms Chamber.escape
end Arena.Exterior
