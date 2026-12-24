import Arena.AltTraceAnchor

/-! Gluing by global maxima. Each cylindrical auxiliary field is
dominated by the proposed profile away from its own forward tail. Thus
the final modification of the maximum is supported in a finite disk. -/
namespace Arena.Alt.Trace
open Arena.Point Arena.Slope

variable {b a : Field} {xs : List (Site × Nat)} {F Q G H L U : Signed}
    {X Y X' Y' : Site} {B : Nat} {P R : Site → Prop}

def Exterior (P : Site → Prop) : Prop :=
  ∃ n : Nat, ∀ x, n < radius x → P x

theorem Exterior.imp (p : Exterior P) (h : ∀ x, P x → R x) : Exterior R := by
  obtain ⟨n,hn⟩ := p
  exact ⟨n,fun x hx => h _ (hn _ hx)⟩

theorem Exterior.both (p : Exterior P) (r : Exterior R) :
    Exterior (fun x => P x ∧ R x) := by
  obtain ⟨n,hn⟩ := p
  obtain ⟨m,hm⟩ := r
  exact ⟨n+m,fun x hx => ⟨hn _ (by omega),hm _ (by omega)⟩⟩

def Lane (X Y : Site) (B : Nat) (x : Site) : Prop :=
  (projection Y x).natAbs ≤ B ∧ 0 ≤ projection X x

def PairCover (F Q : Signed) (X Y X' Y' : Site) : Prop :=
  ∃ B, Exterior (fun x => Q x ≠ F x → Lane X Y B x ∨ Lane X' Y' B x)

def Match (F Q G : Signed) (X Y : Site) : Prop :=
  OnBands Q (fun x => max (F x) (G x)) X Y

def Auxiliary (b : Field) (F Q : Signed) (X Y : Site) : Prop :=
  ∃ G, Physical b G ∧ Cyl X G ∧ Match F Q G X Y

def High (F : Signed) (Y : Site) : Prop :=
  ∀ K : Int, ∃ B : Nat, ∀ x, B < projection Y x → K ≤ F x

def Flat (F Q : Signed) (X Y : Site) : Prop :=
  ∃ L B, Cyl X L ∧ Exterior (fun x => L x ≤ F x) ∧
    ∀ x, projection Y x < -(B:Int) →
      ∃ T : Nat, ∀ j ≥ T, Q (shift x (times j X)) ≤ L x

structure Coast (F Q : Signed) (X Y : Site) : Prop where
  det : determinant X Y ≠ 0
  orth : projection Y X = 0
  rear : Rear F X Y
  high : High F Y
  low : High F (neg Y) ∨ Flat F Q X Y

theorem wide (det : determinant X Y ≠ 0) (B : Nat) (T : Int) :
    Exterior (fun x => (projection Y x).natAbs ≤ B → T < (projection X x).natAbs) := by
  refine ⟨(radius X+radius Y)*(T.natAbs+B),?_⟩
  intro x hx low
  apply Int.lt_of_not_ge
  intro h
  exact Nat.not_le_of_lt hx (NearBox.radius_bound det (by unfold NearBox; omega))

theorem Match.lane (match' : Match F Q G X Y) (det : determinant X Y ≠ 0) (B : Nat) :
    Exterior (fun x => Lane X Y B x → Q x = max (F x) (G x)) := by
  obtain ⟨T,eq⟩ := match' B
  exact (wide det B T).imp (by
    rintro x far ⟨a,c⟩
    exact eq x a (by have := far a; omega))

theorem Flat.bound (low : Flat F Q X Y) (det : determinant X Y ≠ 0)
    (orth : projection Y X = 0) (cy : Cyl X G) (match' : Match F Q G X Y) :
    ∃ B : Nat, Exterior (fun x => projection Y x < -(B:Int) → G x ≤ F x) := by
  obtain ⟨L,B,_,le,under⟩ := low
  refine ⟨B.toNat,le.imp ?_⟩
  intro x hx small
  obtain ⟨T,hT⟩ := under x (by omega)
  obtain ⟨A,hA⟩ := match' (projection Y x).natAbs
  obtain ⟨N,hN⟩ := far (self_pos (det_nz det)) x A
  let j := T+N
  have bound := hT j (by unfold j; omega)
  have ex := hA (shift x (times j X)) (by
    rw [projection_shift,show projection Y (times j X) = _ from projection_sc Y _ _,
      orth,Int.mul_zero,Int.add_zero]; omega) (hN j (by unfold j; omega))
  dsimp only at ex
  rw [ex,cy.multiple] at bound
  omega

theorem Coast.bound (c : Coast F Q X Y) (ge : ∀ x, F x ≤ Q x)
    (phys : Physical b G) (cy : Cyl X G) (match' : Match F Q G X Y) :
    Exterior (fun x => G x ≤ Q x) := by
  obtain ⟨K,hK⟩ := phys.2
  obtain ⟨A,hA⟩ := c.high K
  obtain ⟨B,hB⟩ : ∃ B : Nat, Exterior (fun x => projection Y x < -(B:Int) → G x ≤ F x) := by
    rcases c.low with low|low
    · obtain ⟨B,hB⟩ := low K
      exact ⟨B,0,fun x _ hx => Int.le_trans (hK x) (hB x (by rw [projection_neg]; omega))⟩
    · exact low.bound c.det c.orth cy match'
  obtain ⟨M,back⟩ := c.rear (A+B) K
  obtain ⟨T,eq⟩ := match' (A+B)
  apply (hB.both (wide c.det (A+B) (max M T))).imp
  rintro x ⟨lo,far⟩
  have := ge x
  have := hK x
  by_cases high : (A:Int) < projection Y x
  · have := hA x high; omega
  by_cases low : projection Y x < -(B:Int)
  · have := lo low; omega
  have small : (projection Y x).natAbs ≤ A+B := by omega
  have := far small
  by_cases behind : projection X x ≤ -M
  · have := back x small behind; omega
  · have := eq x small (by omega)
    dsimp only at this
    omega

theorem glue_pair (loc : Local b F) (pay : Good b Q) (ge : ∀ x, F x ≤ Q x)
    (cover : PairCover F Q X Y X' Y') (one : Coast F Q X Y) (two : Coast F Q X' Y')
    (a : Auxiliary b F Q X Y) (d : Auxiliary b F Q X' Y') : Local b Q := by
  obtain ⟨B,cover⟩ := cover
  obtain ⟨G,pg,cg,eg⟩ := a
  obtain ⟨H,ph,ch,eh⟩ := d
  have goal : Exterior (fun x => max (max (F x) (G x)) (H x) = Q x) := by
    apply ((((cover.both (one.bound ge pg cg eg)).both (two.bound ge ph ch eh)).both
      (eg.lane one.det B)).both (eh.lane two.det B)).imp
    rintro x ⟨⟨⟨⟨cov,u⟩,v⟩,g⟩,h⟩
    have := ge x
    by_cases same : Q x = F x
    · omega
    rcases cov same with m|m
    · have := g m; omega
    · have := h m; omega
  exact ((loc.join pg.local).join ph.local).modify pay goal

theorem glue_one (loc : Local b F) (pay : Good b Q) (ge : ∀ x, F x ≤ Q x)
    (cover : ∃ B, Exterior (fun x => Q x ≠ F x → Lane X Y B x))
    (one : Coast F Q X Y) (a : Auxiliary b F Q X Y) : Local b Q := by
  obtain ⟨B,h⟩ := cover
  exact glue_pair loc pay ge ⟨B,h.imp (fun _ hx e => .inl (hx e))⟩ one one a a

#print axioms glue_pair
end Arena.Alt.Trace
