import Arena.Lists
import Arena.Forts

/-! No periodicity assumption. A finite square can be held at a common maximum while
its exterior collar drops by an arbitrarily large prescribed amount. -/
namespace Arena

def Box (r : Nat) (x : Site) : Prop := x.1.natAbs ≤ r ∧ x.2.natAbs ≤ r
instance (r : Nat) (x : Site) : Decidable (Box r x) := by unfold Box; infer_instance
def Rim (r : Nat) (x : Site) := Box (r+1) x ∧ ¬ Box r x

theorem box_near {r : Nat} {x y : Site} (hx : Box r x) (e : Adj x y) : Box (r+1) y := by
  rcases e with rfl|rfl|rfl|rfl <;> simp only [Box,E,W,N,S] at * <;> omega

private theorem to_end (b a : Int) (P : Int → Prop)
    (stepP : ∀ i, a ≤ i → i < b → P i → P (i+1)) (h : a ≤ b) (ha : P a) : P b := by
  have move (n : Nat) (hn : a + n ≤ b) : P (a+n) := by
    induction n with
    | zero => simpa
    | succ n ih =>
      rw [show a + (↑(n+1):Int) = a + n + 1 by omega]
      exact stepP _ (by omega) (by omega) (ih (by omega))
  have hh := move (b-a).toNat (by omega)
  rwa [show a + (↑(b-a).toNat:Int) = b by omega] at hh

private theorem rim_corner {r : Nat} (P : Site → Prop)
    (stepP : ∀ x y, Rim r x → Rim r y → Adj x y → P x → P y)
    (x : Site) (hx : Rim r x) (h : P x) : P (↑(r+1),↑(r+1)) := by
  let k : Int := ↑(r+1)
  have hor (i j : Int) (hi : i.natAbs ≤ r+1) (hj : j.natAbs = r+1) (p : P (i,j)) : P (k,j) := by
    refine to_end k i (fun l => P (l,j)) ?_ (by unfold k; omega) p
    intro l il lk h0
    apply stepP (l,j) (l+1,j) _ _ (Or.inl rfl) h0 <;>
      simp only [Rim,Box] <;> unfold k at lk <;> omega
  have vert (i j : Int) (hi : i.natAbs = r+1) (hj : j.natAbs ≤ r+1) (p : P (i,j)) : P (i,k) := by
    refine to_end k j (fun l => P (i,l)) ?_ (by unfold k; omega) p
    intro l jl lk h0
    apply stepP (i,l) (i,l+1) _ _ (Or.inr (Or.inr (Or.inl rfl))) h0 <;>
      simp only [Rim,Box] <;> unfold k at lk <;> omega
  have hk : k.natAbs = r+1 := by unfold k; omega
  unfold Rim Box at hx
  by_cases a : x.1.natAbs = r+1
  · exact hor _ _ hx.1.1 hk (vert _ _ a hx.1.2 h)
  · exact vert _ _ hk hx.1.2 (hor _ _ hx.1.1 (by omega) h)

theorem rim_connected {r : Nat} (P : Site → Prop)
    (stepP : ∀ x y, Rim r x → Rim r y → Adj x y → P x → P y)
    (h : ∃ x, Rim r x ∧ P x) (y : Site) (hy : Rim r y) : P y := by
  obtain ⟨x,hx,hp⟩ := h
  have hc := rim_corner P stepP x hx hp
  apply Classical.byContradiction
  intro hn
  exact rim_corner (r:=r) (fun z => ¬ P z)
    (fun s t hs ht e ns pt => ns (stepP t s ht hs e.symm pt)) y hy hn hc

def Plateau (b : Field) (r n : Nat) (v : Field) : Prop :=
  Stabilizer b v ∧ (∀ x, v x ≤ n) ∧ ∀ x, Box r x → v x = n
def Deep (b : Field) (r : Nat) (x : Site) : Prop :=
  ∀ L : Nat, ∃ n v, Plateau b r n v ∧ v x + L ≤ n

theorem Plateau.join {b v w : Field} {r n m : Nat} (a : Plateau b r n v)
    (c : Plateau b r m w) :
    Plateau b r (n+m) (fun x => min (v x + m) (w x + n)) := by
  refine ⟨stab_min (stab_shift a.1 m) (stab_shift c.1 n),?_,?_⟩
  · intro x
    have := a.2.1 x
    change min (v x + m) (w x + n) ≤ n+m
    omega
  · intro x hx
    change min (v x+m) (w x+n) = n+m
    rw [a.2.2 x hx,c.2.2 x hx]
    omega

theorem Deep.next {b : Field} {r : Nat} (hb : Stable b) {x y : Site}
    (hx : Deep b r x) (e : Adj x y) (hy : ¬ Box r y) : Deep b r y := by
  intro L
  obtain ⟨n,v,hv,h⟩ := hx (4*L)
  let w : Field := fun z => if z = y then min (v z) (n-L) else v z
  have hw (z : Site) : w z ≤ v z := by unfold w; split <;> omega
  have high (z : Site) : w z ≤ n := Nat.le_trans (hw z) (hv.2.1 z)
  refine ⟨n,w,⟨?_,high,?_⟩,?_⟩
  · intro z
    have hin := incoming_mono hw z
    have ho := hv.1 z
    by_cases hz : z = y
    · subst z
      have l : b y + incoming v y ≤ 4*(n-L)+3 := by
        have := hv.2.1 (E y)
        have := hv.2.1 (W y)
        have := hv.2.1 (N y)
        have := hv.2.1 (S y)
        have := hb y
        unfold incoming
        rcases e.symm with rfl|rfl|rfl|rfl <;> omega
      rw [show w y = min (v y) (n-L) by simp [w]]
      omega
    · rw [show w z = v z by simp [w,hz]]
      omega
  · intro z hz
    have hne : z ≠ y := by intro eq; subst z; contradiction
    simp [w,hne,hv.2.2 z hz]
  · simp only [w,↓reduceIte]
    omega

private theorem mass_at (b : Field) (xs : List Site) (m : Nat) {s : Site}
    (h : s ∈ xs) : b s + m ≤ deposit b (xs.map (fun x => (x,m))) s := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    rw [List.map_cons,deposit,add]
    rcases List.mem_cons.mp h with e|e
    · subst a
      rw [ite_eq_left rfl]
      exact Nat.add_le_add_right (deposit_le _ _ _) _
    · have := ih e; omega

theorem low_on_rim {b : Field} (hb : Stable b) (hne : ¬ Explosive b) (r L : Nat) :
    ∃ x, Rim r x ∧ ∃ n v, Plateau b r n v ∧ v x + L ≤ n := by
  let M := 4*L+4
  let xs := (fortSquare r).map (fun x => (x,M))
  have hn : ¬ Explodes (deposit b xs) :=
    fun h => hne ((explosive_iff_some_list b).mpr ⟨xs,h⟩)
  obtain ⟨u,hu⟩ := no_explosion_iff.mp hn
  obtain ⟨s,hs,hmin⟩ := min_at (Box r) u O (by simp [Box,O])
  let n := u s
  let v : Field := fun z => min (u z) n
  have hsmall : ∀ z, v z ≤ u z := fun _ => Nat.min_le_left _ _
  have pl : Plateau b r n v := by
    refine ⟨stab_truncate (stab_mono (deposit_le b xs) hu) n (fun z _ => hb z),
      fun z => Nat.min_le_right _ _,?_⟩
    exact fun z hz => Nat.min_eq_right (hmin z hz)
  have paid : b s + M ≤ deposit b xs s := mass_at _ _ _ ((mem_fortSquare ..).mpr hs)
  have mid := hu s
  have lo := incoming_mono hsmall s
  have hsum : 4*L+4 + incoming v s ≤ 4*n + 3 := by unfold n; unfold M at paid; omega
  have ex : ∃ y, Adj s y ∧ v y + L < n := by
    unfold incoming at hsum
    by_cases h : v (E s)+L < n
    · exact ⟨_,Or.inl rfl,h⟩
    by_cases hw : v (W s)+L < n
    · exact ⟨_,Or.inr (Or.inl rfl),hw⟩
    by_cases hu : v (N s)+L < n
    · exact ⟨_,Or.inr (Or.inr (Or.inl rfl)),hu⟩
    exact ⟨S s,Or.inr (Or.inr (Or.inr rfl)),by omega⟩
  obtain ⟨x,e,drop⟩ := ex
  exact ⟨x,⟨box_near hs e,fun hx => by have := pl.2.2 x hx; omega⟩,n,v,pl,by omega⟩

private theorem list_bound {α : Type} (P : α → Nat → Prop)
    (xs : List α) (h : ∀ x ∈ xs, ∃ n, P x n) :
    ∃ K : Nat, ∀ x ∈ xs, ∃ n, n ≤ K ∧ P x n := by
  induction xs with
  | nil => exact ⟨0,fun _ e => by simp at e⟩
  | cons a xs ih =>
    obtain ⟨n,hn⟩ := h a (by simp)
    obtain ⟨K,hK⟩ := ih (fun x hx => h x (by simp [hx]))
    refine ⟨max K n,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl|e
    · exact ⟨n,by omega,hn⟩
    · obtain ⟨m,le,hm⟩ := hK x e
      exact ⟨m,by omega,hm⟩

theorem deep_rim {b : Field} (hb : Stable b) (hne : ¬ Explosive b) (r : Nat) :
    ∀ x, Rim r x → Deep b r x := by
  apply rim_connected (Deep b r) (fun _ _ _ hy e h => h.next hb e hy.2)
  apply Classical.byContradiction
  intro h
  let bad (x : Site) (k : Nat) := Rim r x → ¬ ∃ n v, Plateau b r n v ∧ v x + k ≤ n
  have ob (x : Site) : ∃ k, bad x k := by
    by_cases hx : Rim r x
    · apply Classical.byContradiction
      intro hk
      apply h
      refine ⟨x,hx,fun k => Classical.byContradiction ?_⟩
      exact fun he => hk ⟨k,fun _ => he⟩
    · exact ⟨0,fun hx' => False.elim (hx hx')⟩
  obtain ⟨K,hK⟩ := list_bound bad (fortSquare (r+1)) (fun x _ => ob x)
  obtain ⟨x,hx,n,v,pl,lo⟩ := low_on_rim hb hne r K
  obtain ⟨k,le,hk⟩ := hK x ((mem_fortSquare ..).mpr hx.1)
  exact hk hx ⟨n,v,pl,by omega⟩

theorem simultaneous_collar {b : Field} (hb : Stable b) (hne : ¬ Explosive b) (r L : Nat) :
    ∃ n v, Plateau b r n v ∧ ∀ x, Rim r x → v x + L ≤ n := by
  have aux (xs : List Site) :
      ∃ n v, Plateau b r n v ∧ ∀ x ∈ xs, Rim r x → v x + L ≤ n := by
    induction xs with
    | nil => exact ⟨0,fun _ => 0,⟨stable_zero hb,fun _ => Nat.le_refl _,fun _ _ => rfl⟩,
        fun _ h => by simp at h⟩
    | cons a xs ih =>
      obtain ⟨n,v,pl,lo⟩ := ih
      by_cases ha : Rim r a
      · obtain ⟨m,w,ql,ll⟩ := deep_rim hb hne r a ha L
        refine ⟨_,_,pl.join ql,?_⟩
        intro x hx hr
        rcases List.mem_cons.mp hx with rfl|e
        · omega
        · have := lo x e hr; omega
      · refine ⟨n,v,pl,?_⟩
        intro x hx hr
        rcases List.mem_cons.mp hx with rfl|e
        · contradiction
        · exact lo x e hr
  obtain ⟨n,v,pl,h⟩ := aux (fortSquare (r+1))
  exact ⟨n,v,pl,fun x hx => h x ((mem_fortSquare ..).mpr hx.1) hx⟩
end Arena
