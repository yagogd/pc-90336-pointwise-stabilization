import Arena.PinJumpProof

/-! Inspect a successful sector test. The uniform activation depth is
used for the whole certificate. No bound depending on a competing field
is put into that certificate. -/
namespace Arena.Pinned
open Arena.Point Arena.Slope

def Panel.fires (e : Panel) (H h : Signed) (N : Nat) : Prop :=
  ∃ x, Hit H h x ∧ Cone e.X e.Y N x

def Panel.mark (e : Panel) (H : Signed) (x : Site) := H x = e.f x + e.m

variable {b c a : Field} {xs : List (Site × Nat)} {H g h f : Signed}
  {p q D J d N R : Nat} {X Y z : Site} {i j M L m : Int} {e : Panel}

theorem PanelCheck.later (check : PanelCheck b p q xs H N e) (le : N ≤ J) :
    PanelCheck b p q xs H J e := by
  obtain ⟨det,af,in',c,M,L,R,n,ph,pin,flat,tl,across,way⟩ := check
  refine ⟨det,af,in',c,M,L,R,n,ph,pin,flat,tl,across,?_⟩
  by_cases wall : e.wall = true
  · rw [ite_eq_left wall] at way ⊢
    obtain ⟨dx,dy,d,n,k,x,y,s,cost,jump,drain,spill,big,high⟩ := way
    exact ⟨dx,dy,d,n,k,x,y,s,cost,jump,drain,spill,big,by omega⟩
  · rw [ite_eq_right wall] at way ⊢
    obtain ⟨B,C,n,x,y,floor,across,big,high⟩ := way
    exact ⟨B,C,n,x,y,floor,across,big,by omega⟩

theorem PanelCheck.flat (check : PanelCheck b p q xs H N e) :
    ∀ x, Cone e.X e.Y N x → e.mark H x := by
  obtain ⟨_,_,_,_,M,L,R,n,_,_,f,t,_,way⟩ := check
  have cmp : R ≤ N := by
    split at way
    · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ := way
      omega
    · obtain ⟨_,_,_,_,_,_,_,_,_⟩ := way
      omega
  exact fun x hx => f x (cone_nested _ _ R N cmp _ hx)

theorem PanelCheck.plain (check : PanelCheck b p q xs H N e) (simple : e.wall = false) :
    (∃ K : Nat, ∀ x, K < radius x → e.f x + e.m ≤ H x) ∧
    ∀ h, Good b H → Physical b h → (∀ x, h x ≤ H x + 1) → e.fires H h N →
       ∃ U, Patch b xs H h U ∧ (∀ x, U x → e.mark H x) ∧
         ∃ K : Nat, ∀ x, K < radius x → e.mark H x → Hit H h x ∨ U x := by
  obtain ⟨det,af,in',c,M,L,R,n,ph,pin,flat,tl,across,way⟩ := check
  rw [simple,ite_eq_right (by decide : ¬ false = true)] at way
  obtain ⟨B,C,k,x,y,floor,left,big,high⟩ := way
  have data : PlainData H e.f e.m e.X e.Y e.i e.j M L R :=
    ⟨in',flat,floor,left.crosses,across.crosses,big,tl⟩
  refine ⟨data.outside det,?_⟩
  rintro h good phys one ⟨z,hit,deep⟩
  obtain ⟨_,sf⟩ := af.slope_bound ph.hp ph.hq
  exact data.patch ph det x y sf good phys one hit pin
    (by unfold depth; unfold Cone at deep; omega)

structure Cliff (b : Field) (xs : List (Site × Nat)) (H g : Signed) (N : Nat) (e : Panel)
    (t : Site) (d R : Nat) (M L : Int) : Prop where
  shape : WallData H e.f e.m e.X e.Y e.i e.j M L R d
  depth_le : R+d ≤ N
  paid : Good b e.f
  shift_bound : ∃ J, SlopeBound e.f J
  pos : Coercive (Cone e.X e.Y) e.f e.X
  jump : JumpCaps b e.f e.Y e.X d
  period : Period b t
  zero : Cyl t g
  cyl : Cyl t e.f
  det : determinant t e.X ≠ 0
  orth : projection e.X t = 0
  high : 0 < projection e.Y t
  norm : projection e.X e.X = projection t t
  pins : ∀ x ∈ Finite.sources xs, projection e.X x ≤ M ∧ projection e.Y x ≤ M
  raise : ∀ h, Good b H → Physical b h → (∀ x, h x ≤ H x + 1) → e.fires H h N →
    Raised H h e.f e.m e.X e.Y e.i e.j M (Added H h e.f e.m e.X e.Y M)

theorem PanelCheck.wall (check : PanelCheck b p q xs H N e) (wall : e.wall = true)
    (per : Axial b p q) (stable : Stable b) (grad : GradientBound b D) (af0 : Affine p q O g) :
    ∃ t d R M L, Cliff b xs H g N e t d R M L := by
  obtain ⟨det,af,in',c,M,L,R,n,ph,pin,flat,tl,across,way⟩ := check
  rw [ite_eq_left wall] at way
  obtain ⟨dx,dy,d,n,k,x,y,s,cost,jump,drain,spill,big,high⟩ := way
  obtain ⟨cap,t,pt,ct,cy,dt,orth,up,norm⟩ := jump.sound per stable grad af af0
  have data : WallData H e.f e.m e.X e.Y e.i e.j M L R d :=
    ⟨in',flat,drain.drain,spill.spills,across.crosses,big,tl⟩
  obtain ⟨J,sf⟩ := af.slope_bound ph.hp ph.hq
  refine ⟨t,d,R,M,L,data,by omega,ph.good,⟨J,sf⟩,cost,cap,pt,ct,cy,dt,orth,up,norm,pin,?_⟩
  rintro h good phys one ⟨z,hit,deep⟩
  have atz := data.contact hit one (by unfold Cone at deep; unfold depth; omega)
  exact data.raised ph det x y s cost cap sf good phys one atz
    (by unfold Cone at deep; unfold depth; omega)

#print axioms PanelCheck.plain
#print axioms PanelCheck.wall
end Arena.Pinned
