import Arena.PointWallCross
import Arena.PinCompare

/-! Existence of all path parameters used by the local checks. -/
namespace Arena.Finite
open Arena.Slope

variable {H f : Signed} {p q : Nat} {v : Site} {V : List Site}

theorem Shape.strict_lower (sh : Shape V (p*q) H) (hp : 0 < p) (hq : 0 < q)
    (af : Affine p q v f) (m : Int) :
    Tabular (fun x => decide (H x < f x + m)) := by
  have eq : (fun x => decide (H x < f x+m)) = (fun x => decide (H x ≤ f x+(m-1))) := by
    funext x
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    omega
  rw [eq]
  exact sh.compare hp hq (af.plus (m-1))

theorem Shape.strict_upper (sh : Shape V (p*q) H) (hp : 0 < p) (hq : 0 < q)
    (af : Affine p q v f) (m : Int) :
    Tabular (fun x => decide (f x + m < H x)) := by
  have eq : (fun x => decide (f x+m < H x)) = (fun x => !decide (H x ≤ f x+m)) := by
    funext x
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not]
    omega
  rw [eq]
  exact (sh.compare hp hq (af.plus m)).map (!·)

end Arena.Finite

namespace Arena.Pinned

open Arena.Slope Arena.Point

variable {b c a : Field} {xs : List (Site × Nat)} {H g h f : Signed}
  {p q D J R B : Nat} {X Y z v d x y : Site} {i j A k m M L : Int}
  {P Q : Site → Prop} {dx : Bool}

theorem tail_tabular [DecidablePred P]
    (tab : Finite.Tabular (fun x => decide (P x))) (det : determinant X Y ≠ 0) :
    ∃ d Q, Tail P Q X Y d := by
  obtain ⟨ns,U,V,W,hu,hv,table⟩ := tab
  obtain ⟨w,pos,orth⟩ := axis_dir (det_swap det)
  exact ⟨_,Tail.of_uniform hu hv table det orth pos⟩

theorem drain_ready (tab : Finite.Tabular (fun x => decide (H x < f x + m)))
    (det : determinant X Y ≠ 0) (env : Finite.PinnedEnvelope b (Finite.sources xs) a H)
    (good : Good b f) (inside : Inside H f (m+1) X Y i j)
    (across : ∃ T : Int, ∀ x, T ≤ projection X x → m ≤ H x - f x) :
    ∃ (M : Int) (n : Nat), DrainStep H f m X Y M n := by
  obtain ⟨_,_,tail⟩ := tail_tabular tab det
  exact drain_complete tail env good inside across

theorem spill_ready (tab : Finite.Tabular (fun x => decide (f x + m < H x)))
    (det : determinant X Y ≠ 0) (phase : PhaseData b c p q f)
    (rec' : Recurrent c) (good : Good b H)
    (cut : ∀ x, Cone X Y R x → H x = f x + m) (i A : Int) :
    ∃ (L : Int) (n : Nat), SpillStep H f m X Y i A L n := by
  obtain ⟨_,_,tail⟩ := tail_tabular tab det
  exact spill_complete tail phase rec' good cut i A

theorem cross_ready (tab : Finite.Tabular (fun x => decide (f x + m < H x)))
    (det : determinant X Y ≠ 0)
    (cut : ∀ x, Cone X Y R x → H x = f x + m)
    (inside : Inside H f (m+1) X Y i j)
    (many : ∀ A : Int, ∃ L, Crosses H f m X Y i A L)
    (A : Int) :
    ∃ (L : Int) (n : Nat), CrossStep H f m X Y i A L n := by
  obtain ⟨_,_,tail⟩ := tail_tabular tab det
  exact cross_complete tail cut inside many A

#print axioms cross_ready

end Arena.Pinned
