import Arena.AltTraceAccept

/-! Mask gluing for either one zero-cost ray or two distinct rays.
There is no local admissibility requirement on the proposed bits,
even inside their finite exceptional box. -/
namespace Arena.Alt.Trace
open Arena.Point Arena.Slope Arena.Finite

variable {b : Field} {H F Q : Signed} {ns V : List Site} {p q D A L : Nat}
    {X Y X' Y' : Site} {rs : Rays} {base bits : Region} {f g : Face} {hi hj : Bool}

theorem exterior_pair (loc : Local b F) (ge : ∀ x, F x ≤ Q x)
    (cover : PairCover F Q X Y X' Y') (one : Coast F Q X Y) (two : Coast F Q X' Y')
    (a : Auxiliary b F Q X Y) (d : Auxiliary b F Q X' Y') :
    ∃ U, Local b U ∧ Exterior (fun x => U x = Q x) := by
  obtain ⟨B,cover⟩ := cover
  obtain ⟨G,pg,cg,eg⟩ := a
  obtain ⟨J,pj,cj,ej⟩ := d
  refine ⟨_,(loc.join pg.local).join pj.local,?_⟩
  apply ((((cover.both (one.bound ge pg cg eg)).both (two.bound ge pj cj ej)).both
    (eg.lane one.det B)).both (ej.lane two.det B)).imp
  rintro x ⟨⟨⟨⟨cov,u⟩,v⟩,g⟩,h⟩
  have := ge x
  by_cases same : Q x = F x
  · omega
  rcases cov same with m|m
  · have := g m; omega
  · have := h m; omega

def Listed (rs : Rays) (X Y X' Y' : Site) : Prop :=
  ∀ r ∈ rs, r = (X,Y) ∨ r = (X',Y')

theorem Adds.cover (adds : Adds base bits A rs)
    (tail : Exterior (fun x => F x = marked H base x)) (all : Listed rs X Y X' Y') :
    PairCover F (fun x => max (F x) (marked H bits x)) X Y X' Y' := by
  refine ⟨A,tail.imp ?_⟩
  intro x hx ne
  obtain ⟨r,mem,lane⟩ := adds.2 x (by
    intro same
    apply ne
    dsimp only
    rw [hx,marked,marked,same]; omega)
  rcases all r mem with rfl|rfl
  · exact .inl lane
  · exact .inr lane

theorem glue_masks (hp : 0 < p) (hq : 0 < q) (s : ShapeData ns V p q D L H)
    (u : Uniform ns p q D base) (loc : Local b F)
    (tail : Exterior (fun x => F x = marked H base x))
    (hf : Ready b V F f hi) (hg : Ready b V F g hj)
    (sf : Separate rs f.T (faceAxis f hi)) (sg : Separate rs g.T (faceAxis g hj))
    (all : Listed rs f.T (faceAxis f hi) g.T (faceAxis g hj)) (A : Nat) :
    ∃ M : Nat, ∀ B ≥ M, ∀ (bits : Region), Profile ns p q D A rs bits →
      Adds base bits A rs → ∀ d e,
      matchTest f b d B ns V p q D A rs H base bits = true →
      matchTest g b e B ns V p q D A rs H base bits = true →
      ∃ U, Local b U ∧ Exterior (fun x => U x = marked H bits x) := by
  obtain ⟨m,up⟩ := hf.test hp hq s u tail sf A
  obtain ⟨n,dn⟩ := hg.test hp hq s u tail sg A
  refine ⟨m+n,?_⟩
  intro B size bits v ad d e one two
  let Q (x : Site) := max (F x) (marked H bits x)
  have ext : Exterior (fun x => Q x = marked H bits x) := tail.imp (by
    intro x hx; unfold Q; rw [hx,Int.max_eq_right (ad.ge H x)])
  obtain ⟨a,c⟩ := up B (by omega) bits v ad Q ext d one
  obtain ⟨d,k⟩ := dn B (by omega) bits v ad Q ext e two
  obtain ⟨U,hu,eq⟩ := exterior_pair loc (fun _ => Int.le_max_left ..) (ad.cover tail all)
    a d c k
  exact ⟨U,hu,(eq.both ext).imp (fun _ h => h.1.trans h.2)⟩

theorem glue_mask (hp : 0 < p) (hq : 0 < q) (s : ShapeData ns V p q D L H)
    (u : Uniform ns p q D base) (loc : Local b F)
    (tail : Exterior (fun x => F x = marked H base x))
    (hf : Ready b V F f hi) (A : Nat) :
    let rs := [(f.T,faceAxis f hi)]
    ∃ M : Nat, ∀ B ≥ M, ∀ (bits : Region), Profile ns p q D A rs bits →
      Adds base bits A rs → ∀ d,
      matchTest f b d B ns V p q D A rs H base bits = true →
      ∃ U, Local b U ∧ Exterior (fun x => U x = marked H bits x) := by
  intro rs
  have sep : Separate rs f.T (faceAxis f hi) := by
    intro r hr
    rw [List.mem_singleton.mp hr]
    exact .inl rfl
  obtain ⟨M,ok⟩ := glue_masks hp hq s u loc tail hf hf sep sep
    (fun _ hr => .inl (List.mem_singleton.mp hr)) A
  exact ⟨M,fun B hb bits v ad d yes => ok B hb bits v ad d d yes yes⟩

#print axioms glue_masks
#print axioms glue_mask
end Arena.Alt.Trace
