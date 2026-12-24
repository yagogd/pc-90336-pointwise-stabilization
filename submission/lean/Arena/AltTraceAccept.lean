import Arena.AltTraceWidth

/-! A single width, fixed before the choice of a candidate correction,
suffices for a true zero-cost ray. -/
namespace Arena.Alt.Trace
open Arena.Point Arena.Slope Arena.Finite

variable {b : Field} {H F Q U V W G : Signed} {ns vs : List Site}
  {p q D A B k L : Nat} {X Y : Site} {rs : Rays} {base bits : Region} {f : Face} {hi : Bool}

theorem Match.of_bands (e : OnBands F V X Y) (a : OnBands Q W X Y)
    (link : ∀ x, W x = max (V x) (G x)) : Match F Q G X Y := by
  intro B
  obtain ⟨T,ht⟩ := e B
  obtain ⟨U,hu⟩ := a B
  refine ⟨T+U,?_⟩
  intro x small high
  exact (hu x small (by omega)).trans (by dsimp only; rw [link x,ht x small (by omega)])

theorem Ready.use_window (h : Ready b vs F f hi) (pk : 0 < k)
    (ag : Along F V (times k f.T)) (traceV : OnBands F V f.T (faceAxis f hi)) (A : Nat) :
    ∃ M : Nat, ∀ B ≥ M, ∀ Q W,
      OnBands Q W f.T (faceAxis f hi) →
      (∀ x, A < (projection (faceAxis f hi) x).natAbs → W x = V x) →
      (∃ G, Physical b G ∧ Cyl f.T G ∧ f.Window B V W G) →
      Coast F Q f.T (faceAxis f hi) ∧ Auxiliary b F Q f.T (faceAxis f hi) := by
  let X := f.T
  let Y := faceAxis f hi
  have orth : projection Y X = 0 := faceAxis_null f hi
  obtain ⟨r,w,ar,up⟩ := h.top.border pk ag A
  obtain ⟨s,u,as',down⟩ : ∃ s u : Nat, A < s ∧ Border b V X (neg Y) s u := by
    rcases h.bottom with a|a
    · exact a.border pk ag A
    · exact a.border pk (tangent_ne f) ag A
  let C := r+w+2*radius Y+(s+u+2*radius (neg Y))
  obtain ⟨M,size⟩ := face_width f hi C
  refine ⟨M,?_⟩
  rintro B large Q W traceW eq ⟨G,phys,cy,test⟩
  have check : Agrees V W G Y C := fun x hx => test x (Nat.le_trans (size _ hx) large)
  have above (x : Site) (hx : (r:Int) ≤ projection Y x) : W x = V x :=
    eq x (by change _ < (projection Y x).natAbs; omega)
  have below (x : Site) (hx : (s:Int) ≤ projection (neg Y) x) : W x = V x :=
    eq x (by change _ < (projection Y x).natAbs; rw [projection_neg] at hx; omega)
  obtain ⟨g,pg,cg,ok⟩ := borders up down orth above below phys cy check
    (by unfold C Y; omega) (by unfold C Y; omega)
  refine ⟨⟨tangent_det _ _,orth,h.rear,h.top.1,?_⟩,g,pg,cg,Match.of_bands traceV traceW ok⟩
  rcases h.bottom with a|a
  · exact .inl a.1
  · exact .inr (a.flat pk ag traceW (tangent_ne f) orth eq)

theorem Ready.test (h : Ready b vs F f hi)
    (hp : 0 < p) (hq : 0 < q) (s : ShapeData ns vs p q D L H)
    (u : Uniform ns p q D base) (tail : Exterior (fun x => F x = marked H base x))
    (sep : Separate rs f.T (faceAxis f hi)) (A : Nat) :
    ∃ M : Nat, ∀ B ≥ M, ∀ (bits : Region), Profile ns p q D A rs bits →
      Adds base bits A rs → ∀ Q, Exterior (fun x => Q x = marked H bits x) →
      ∀ d, matchTest f b d B ns vs p q D A rs H base bits = true →
      Coast F Q f.T (faceAxis f hi) ∧ Auxiliary b F Q f.T (faceAxis f hi) := by
  let k := period p q rs
  have pk : 0 < k := period_pos hp hq _
  have det := tangent_det f hi
  have orth : projection (faceAxis f hi) f.T = 0 := faceAxis_null _ _
  have u' := profile_base hp hq u A rs
  have ev := maskTrace_bands hp hq s u' h.zero det orth tail
  have cv := maskTrace_cyl hp hq s u' h.zero
  obtain ⟨M,hm⟩ := h.use_window pk (ev.along cv pk det orth) ev A
  refine ⟨M,?_⟩
  intro B large bits v adds Q qtail d ok
  exact hm B large Q _ (maskTrace_bands hp hq s v h.zero det orth qtail)
    (adds.away hp hq sep orth ns vs D H) (matchTest_extract hp hq s u v h.per h.zero ok)

#print axioms Ready.test
end Arena.Alt.Trace
