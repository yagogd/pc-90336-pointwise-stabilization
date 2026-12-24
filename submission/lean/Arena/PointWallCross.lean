import Arena.PointWallComplete

/-! A corridor-crossing test also works for an ordinary positive edge.
The compact path bound is obtained on the limiting strip, then moved
back up the ray. -/
namespace Arena.Pinned

open Arena.Slope Arena.Point Arena.Alt.Trace

variable {b c a : Field} {xs : List (Site × Nat)} {H g h f : Signed}
  {p q D J R B : Nat} {X Y z v d x y u : Site} {i j A k m M L : Int}
  {P Q : Site → Prop} {dx : Bool}

theorem cross_complete (tail : Tail (fun x => f x + m < H x) Q X Y d)
    (cut : ∀ x, Cone X Y R x → H x = f x + m)
    (inside : Inside H f (m+1) X Y i j)
    (many : ∀ A : Int, ∃ L, Crosses H f m X Y i A L)
    (A : Int) :
    ∃ (L : Int) (n : Nat), CrossStep H f m X Y i A L n := by
  let B := i.natAbs+R
  have side (x) (high : (R:Int) ≤ projection Y x) (hx : f x + m < H x) :
      projection X x < R := by
    exact Int.lt_of_not_ge (fun e => by have := cut x ⟨e,high⟩; omega)
  obtain ⟨T,eq⟩ := tail.fit B
  obtain ⟨K,go⟩ := many (max T R)
  have lower (x) (hx : projection X x ≤ i) : Q x := by
    obtain ⟨n,h⟩ := tail.forward x
    apply (h n (Nat.le_refl _)).mp
    apply Int.lt_of_not_ge; intro fail
    have := (inside (shift x (times n d)) (by omega)).1
    rw [tail.keeps] at this
    omega
  have fit (x) (high : max T R ≤ projection Y x) (hx : f x + m < H x) : Q x := by
    by_cases small : projection X x ≤ i
    · exact lower x small
    have := side x (by omega) hx
    exact (eq x (by unfold B; omega) (by omega)).mp hx
  have path (x) (hx : Q x) : ∃ y, Reach Q x y ∧ projection X y ≤ i := by
    obtain ⟨n,h⟩ := tail.to_infinity K x
    obtain ⟨ok,high⟩ := h n (Nat.le_refl _)
    obtain ⟨y,r,e⟩ := go _ (ok.mpr hx) high
    let w := shift y (neg (times (n:Int) d))
    have back : shift w (times n d) = y := by
      apply Prod.ext <;> simp only [w,shift,neg] <;> omega
    refine ⟨w,reach_unshift (tail.inv.many n) ?_,?_⟩
    · rw [back]
      apply r.mono
      intro z hz
      have := hz.1
      unfold Crest at this
      exact fit z hz.2 (by omega)
    · rw [← back,tail.keeps] at e
      exact e
  obtain ⟨n,L,ok⟩ := tail.paths B A (T:=fun _ y => projection X y ≤ i)
    (fun u v h j => by rw [tail.keeps]; exact h) path
  refine ⟨max L (max A R),n,?_⟩
  intro x hx high
  by_cases lo : projection X x ≤ i
  · exact ⟨x,.here ⟨hx,by omega⟩,lo⟩
  have := side x (by omega) hx
  exact ok x (by unfold B; omega) (by omega) hx

theorem cross_positive (phase : PhaseData b c p q f)
    (env : Finite.PinnedEnvelope b (Finite.sources xs) a H)
    (cost : Coercive (Cone X Y) f Y) (det : determinant X Y ≠ 0)
    (sh : GradientBound b D) (sf : SlopeBound f J)
    (fixed : Fixed H f m X Y) (block : ¬ReverseOffer c p q X Y dx)
    (i A : Int) : ∃ L, Crosses H f m X Y i A L := by
  obtain ⟨L,hL⟩ := trap_positive phase cost det (env.localize.slope sh) sf (fixed.peak det)
    block (pinpoint env) i A
  exact ⟨max L A,crosses_of_no_trap (fun x hx tx => hL x hx (by omega)) (by omega)⟩

theorem cross_now (phase : PhaseData b c p q f) (det : determinant X Y ≠ 0)
    (sf : SlopeBound f J) (cost : Coercive (Cone X Y) f Y)
    (block : ¬ReverseOffer c p q X Y dx) (xa : Point.Axis c Q X Y dx M)
    (big : M ≤ L) (inc : ∀ x, L ≤ projection Y x → M ≤ projection X x → h x - f x = m+1 → Q x)
    (physical : Physical b h) (le : ∀ x, h x ≤ H x+1) (hit : h z - f z = m+1)
    (tall : L ≤ projection Y z - armBudget p q Y) (up : A ≤ L)
    (step : CrossStep H f m X Y i A L B) :
    ArmTo (Crest (fun x => max (H x) (h x)) f (m+1)) X Y z i A :=
  pull_competitor phase det sf cost block xa big inc physical le hit tall up step.crosses.no_trap

#print axioms cross_complete
#print axioms cross_positive

end Arena.Pinned
