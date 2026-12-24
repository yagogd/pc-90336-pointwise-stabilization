import Arena.PointWallNoIsles
import Arena.PointWallMoves

/-! Terminating local checks for the two directions of additional
progress needed at a tangent. -/
namespace Arena.Pinned

open Arena.Slope Arena.Point Arena.Alt.Trace

variable {b c a : Field} {xs : List (Site × Nat)} {H g h f : Signed}
  {p q D J R B : Nat} {X Y z v d x y : Site} {i j A k m : Int}
  {P Q : Site → Prop}

theorem Tail.loop (tail : Tail P Q X Y d) (big : Escapes Q x)
    (bound : ∀ z, Reach Q x z → (projection X z).natAbs ≤ B) :
    Reach Q x (shift x d) := by
  let V (z) := Q z ∧ (projection X z).natAbs ≤ B
  have inv : Alt.Trace.Invariant V d := by
    intro w
    unfold V
    rw [tail.inv,projection_shift,tail.tangent,Int.add_zero]
  have wide : Escapes V x := by
    intro n
    obtain ⟨z,r,far⟩ := big n
    refine ⟨z,?_,far⟩
    clear far
    induction r with
    | base h => exact .base ⟨h,bound _ (.base h)⟩
    | step e q h ih => exact ih.step q ⟨h,bound _ (e.step q h)⟩
  exact (strip_period inv tail.nonzero tail.tangent tail.axis
    (B:=B) (fun _ hz => hz.2) wide).mono (fun _ h => h.1)

theorem drain_complete (tail : Tail (fun x => H x < f x + m) Q X Y d)
    (env : Finite.PinnedEnvelope b (Finite.sources xs) a H) (good : Good b f)
    (inside : Inside H f (m+1) X Y i j)
    (across : ∃ T : Int, ∀ x, T ≤ projection X x → m ≤ H x - f x) :
    ∃ (M : Int) (n : Nat), DrainStep H f m X Y M n := by
  obtain ⟨K,hK⟩ := across
  let B := i.natAbs + K.natAbs
  have side (x) (hx : H x < f x + m) : (projection X x).natAbs ≤ B := by
    have := (inside x (by omega)).1
    have small : projection X x < K := Int.lt_of_not_ge (fun e => by have := hK x e; omega)
    unfold B; omega
  have lane := tail.limit 0 (fun t => t.natAbs ≤ B) (fun x _ hx => side x hx)
  have esc (x) (hx : Q x) := tail.escapes _ (deficit_unbounded env (good.plus m) (Y:=Y)) hx
  have backward (x) (hx : Q x) : ∃ y, Reach Q x y ∧ projection Y y < projection Y x := by
    have path := tail.loop (esc x hx) (B:=B) (fun z hz => lane _ hz.finish)
    let y := shift x (neg d)
    have back : shift y d = x := by
      apply Prod.ext <;> simp only [y,shift,neg] <;> omega
    refine ⟨y,reach_unshift tail.inv ?_,?_⟩
    · rw [back]; exact path.symm
    · have eq := projection_shift Y y d
      rw [back] at eq
      have := tail.pos; omega
  obtain ⟨n,L,ok⟩ := tail.paths B j (T:=fun x y => projection Y y < projection Y x)
    (fun x y e _ => by rw [projection_shift,projection_shift]; omega) backward
  refine ⟨max L B,n,?_⟩
  intro x hx
  have := side x hx
  refine ⟨by omega,?_⟩
  by_cases late : L ≤ projection Y x
  · obtain ⟨y,r,e⟩ := ok _ this late hx
    exact .inr ⟨y,r.mono (fun _ h => h.1),e⟩
  · exact .inl (by omega)

theorem spill_complete (tail : Tail (fun x => f x + m < H x) Q X Y d)
    (phase : PhaseData b c p q f) (rec' : Recurrent c) (good : Good b H)
    (cut : ∀ x, Cone X Y R x → H x = f x + m) (i A : Int) :
    ∃ (L : Int) (n : Nat), SpillStep H f m X Y i A L n := by
  let B := i.natAbs+R
  have side (x) (high : (R:Int) ≤ projection Y x) (hx : f x + m < H x) :
      projection X x < R := by
    exact Int.lt_of_not_ge (fun e => by have := cut x ⟨e,high⟩; omega)
  have lane := tail.limit R (fun t => t < R) side
  let T (u v) := projection X v ≤ i ∨ projection Y u < projection Y v
  have path (x) (hx : Q x) : ∃ y, Reach Q x y ∧ T x y := by
    by_cases exits : ∃ y, Reach Q x y ∧ projection X y ≤ i
    · obtain ⟨y,path,e⟩ := exits
      exact ⟨y,path,.inl e⟩
    have esc := tail.escapes 0 (fun _ h _ => excess_unbounded phase rec' good h) hx
    have loop := tail.loop esc (B:=B) (fun z hz => by
      have := lane _ hz.finish
      have : i < projection X z := Int.lt_of_not_ge (fun e => exits ⟨z,hz,e⟩)
      unfold B; omega)
    exact ⟨_,loop,.inr (by rw [projection_shift]; have := tail.pos; omega)⟩
  obtain ⟨n,L,ok⟩ := tail.paths B A (T:=T) (fun u v h j => by
    unfold T
    rw [tail.keeps,projection_shift,projection_shift]
    unfold T at h; omega) path
  refine ⟨max L (max A R),n,?_⟩
  intro x hx high
  by_cases lo : projection X x ≤ i
  · exact ⟨x,.here ⟨hx,by omega⟩,.inl lo⟩
  have := side x (by omega) hx
  exact ok x (by unfold B; omega) (by omega) hx

#print axioms drain_complete
#print axioms spill_complete

end Arena.Pinned
