import Arena.PinAsym

/-! A boundary parallel to an edge can be used to protect the pins,
instead of extending the contact arm across that edge. This gives
sharpness for the entire half-plane on the high side of that boundary. -/
namespace Arena.Pinned
open Arena.Slope Arena.Point

def Inside (H f : Signed) (m : Int) (X Y : Site) (i j : Int) : Prop :=
  ∀ x, H x - f x < m → i < projection X x ∧ j < projection Y x

def Peak (H f : Signed) (m : Int) (X Y : Site) : Prop :=
  Often (fun x => H x - f x = m) (depth X Y) ∧
  ∃ R : Int, ∀ x, R ≤ depth X Y x → H x - f x ≤ m

def Fixed (H f : Signed) (m : Int) (X Y : Site) : Prop :=
  ∃ R : Nat, ∀ x, Cone X Y R x → H x - f x = m

def Crest (H f : Signed) (m : Int) (x : Site) := m ≤ H x - f x

variable {b c a : Field} {xs : List (Site × Nat)} {H g f : Signed}
  {p q : Nat} {X Y : Site} {i j M k m : Int}

theorem Inside.swap (inside : Inside H f m X Y i j) : Inside H f m Y X j i :=
  fun x hx => And.symm (inside x hx)

theorem Peak.swap (peak : Peak H f m X Y) : Peak H f m Y X := by
  have eq : depth Y X = depth X Y := funext (fun x => Int.min_comm ..)
  unfold Peak; rw [eq]; exact peak

theorem Fixed.swap (fixed : Fixed H f m X Y) : Fixed H f m Y X := by
  obtain ⟨R,hR⟩ := fixed
  exact ⟨R,fun x hx => hR x (And.symm hx)⟩

theorem Peak.fixed (peak : Peak H f m X Y)
    (low : ∃ T : Int, ∀ x, T ≤ projection X x → m ≤ H x - f x) :
    Fixed H f m X Y := by
  obtain ⟨T,ht⟩ := low
  obtain ⟨K,hk⟩ := peak.2
  refine ⟨T.natAbs + K.natAbs,fun x hx => ?_⟩
  unfold Cone at hx
  exact Int.le_antisymm (hk x (by unfold depth; omega)) (ht x (by omega))

theorem protect_plain (env : Finite.PinnedEnvelope b (Finite.sources xs) a H)
    (good : Good b f) (det : determinant X Y ≠ 0) (inside : Inside H f m X Y i j)
    (peak : Peak H f m X Y) (arc : Arcs (Crest H f m) X Y i j) : Fixed H f m X Y := by
  obtain ⟨R,h⟩ := arc.protect env (good.plus m) det
    (fun x hx => by unfold Crest; omega) (fun x hx => inside x (by omega))
  apply peak.fixed
  refine ⟨(radius X * R : Nat)+1,fun x hx => ?_⟩
  have := h x (far_site X R x (by omega))
  omega

theorem protect_wall_high (env : Finite.PinnedEnvelope b (Finite.sources xs) a H)
    (phase : PhaseData b c p q f) (det : determinant X Y ≠ 0)
    (inside : Inside H f m X Y i j) (peak : Peak H f m X Y) (wall : FullFront c X)
    (arc : Arcs (Crest H f m) X Y k j) (lower : ∃ z, ∀ x, z ≤ H x - f x) :
    ∃ T : Int, ∀ x, T ≤ projection X x → m ≤ H x - f x := by
  let L (n : Int) := ∃ T : Int, ∀ x, T ≤ projection X x → n ≤ H x - f x
  obtain ⟨z,hz⟩ := lower
  have start : L z := ⟨0,fun x _ => hz x⟩
  have high (n : Int) (hn : L n) : n ≤ m := by
    obtain ⟨T,hT⟩ := hn
    obtain ⟨x,hx,t⟩ := peak.1 T
    exact hx ▸ hT x (by unfold depth at t; omega)
  obtain ⟨n,hn,top⟩ := intMax L id _ start m high
  have eq : n = m := by
    have := high n hn
    apply Int.le_antisymm this
    apply Int.le_of_not_gt
    intro lt
    obtain ⟨T,hT⟩ := hn
    let K := max (T+radius X) k
    obtain ⟨g,gg,le,lo,U,hi⟩ := slide phase (det_nz det) wall K
    have link := env.localize.good.splice (U:=fun x => K < projection X x) (gg.plus n)
      (by
        intro x y up edge out
        have := projection_step X edge.symm
        have := hT y (by unfold K at up; omega)
        have := lo y (by omega)
        omega)
    obtain ⟨R,hr⟩ := arc.protect env link det
      (fun x hx => by unfold Crest; have := le x; split at hx <;> omega)
      (by
        intro x hx
        have := le x
        split at hx
        · exact ⟨by unfold K at *; omega,(inside x (by omega)).2⟩
        · omega)
    have bigger : L (n+1) := by
      refine ⟨max (K+1) (max U ((radius X * R : Nat)+1)),fun x hx => ?_⟩
      have h := hr x (far_site X R x (by omega))
      rw [ite_eq_left (show K < projection X x by omega),hi x (by omega)] at h
      omega
    exact Int.not_le_of_gt (show n < n+1 by omega) (top _ bigger)
  subst n
  exact hn

theorem protect_wall (env : Finite.PinnedEnvelope b (Finite.sources xs) a H)
    (phase : PhaseData b c p q f) (det : determinant X Y ≠ 0)
    (inside : Inside H f m X Y i j) (peak : Peak H f m X Y) (wall : FullFront c X)
    (arc : Arcs (Crest H f m) X Y k j) (lower : ∃ z, ∀ x, z ≤ H x - f x) :
    Fixed H f m X Y :=
  peak.fixed (protect_wall_high env phase det inside peak wall arc lower)

end Arena.Pinned
