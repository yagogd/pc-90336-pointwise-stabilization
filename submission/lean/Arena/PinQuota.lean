import Arena.PinReject
import Arena.PinTail
import Arena.PointWall

/-! A breach against an alleged upper bound can be enlarged on several
regions at once. The proof uses the signed residual even at the boundary
of the source set, without clipping it to a stable configuration. -/
namespace Arena.Pinned
open Arena.Point Arena.Slope

def Locked (xs : List (Site × Nat)) (a : Field) (H : Signed) (x : Site) : Prop :=
  x ∈ Finite.sources xs ∧ H x = a x

def Hit (H h : Signed) (x : Site) := H x < h x

def Patch (b : Field) (xs : List (Site × Nat)) (H h : Signed) (U : Site → Prop) : Prop :=
  ∀ x, U x → x ∉ Finite.sources xs ∧ SQuota (res b H) (fun y => Hit H h y ∨ U y) x

variable {b c a : Field} {xs : List (Site × Nat)} {H g h f : Signed}
    {X Y z : Site} {i j M m : Int} {U T B E : Site → Prop}

theorem quota_at (ok : At b (raise H T) z) (hz : T z) : SQuota (res b H) T z := by
  have := flag_add T (Arena.E z)
  have := flag_add T (W z)
  have := flag_add T (N z)
  have := flag_add T (S z)
  have := flag_one hz
  unfold At raise at ok
  unfold SQuota res incoming
  omega

theorem quota_below (ok : At b g z) (hz : T z) (peak : g z = H z+1)
    (le : ∀ y, Adj z y → g y ≤ raise H T y) : SQuota (res b H) T z :=
  quota_at (ok.lift (by rw [raise,flag_one hz,peak]) le) hz

theorem hit_bound (le : ∀ x, h x ≤ H x+1) (sub : ∀ x, Hit H h x → T x)
    (x : Site) : max (H x) (h x) ≤ raise H T x := by
  unfold raise
  by_cases e : Hit H h x
  · rw [flag_one (sub x e)]
    have := le x
    omega
  · have := flag_range T x
    unfold Hit at e
    omega

theorem Raised.patch (r : Raised H h f m X Y i j M U) (good : Good b f)
    (pins : ∀ x ∈ Finite.sources xs, projection X x ≤ M ∧ projection Y x ≤ M)
    (one : ∀ x, h x ≤ H x+1) : Patch b xs H h U := by
  intro x hx
  have eq := (r.exact x hx).1
  refine ⟨fun pin => by have := pins x pin; have := r.away x hx; omega,?_⟩
  apply quota_below (good.plus (m+1) x) (.inr hx) (by omega)
  intro y e
  by_cases hy : U y
  · rw [raise,flag_one (show Hit H h y ∨ U y from .inr hy)]
    have := (r.exact y hy).1
    omega
  · exact Int.le_trans (r.edge x hx y e hy) (hit_bound one (fun _ q => .inl q) y)

theorem TailLocal.valid (loc : TailLocal b (raise H B)) :
    Exterior.ValidTail (res b H) B := by
  obtain ⟨K,hK⟩ := loc.pays
  exact ⟨K,fun x hx inB => quota_at (hK x hx) inB⟩

theorem TailLocal.no_change (loc : TailLocal b (raise H B))
    (env : Finite.PinnedEnvelope b (Finite.sources xs) a H) :
    ¬Exterior.Change (res b H) (Locked xs a H) B E := by
  rintro ⟨T,⟨z,hz⟩,ad,⟨K,e⟩,pay⟩
  have same (x) (hx : K < radius x) : raise H B x = raise H T x := by
    unfold raise flag
    rw [e x hx]
  have ok := (loc.congr ⟨K,same⟩).recover (good_raise env.localize.good pay)
  have cap : Finite.Capped (Finite.sources xs) a (raise H T) := by
    intro x hx
    have := env.ceiling x hx
    unfold raise
    by_cases tx : T x
    · have ne : H x ≠ a x := fun e => (ad.1 x tx).1 ⟨hx,e⟩
      have := flag_range T x
      omega
    · rw [flag_zero tx]; omega
  have := env.major_local ok cap z
  rw [raise,flag_one hz] at this
  omega

/-- The additions need not be disjoint or connected. -/
theorem patched_change {α : Type} {L : List α} {U : α → Site → Prop}
    (phys : Physical b h) (cap : Finite.Capped (Finite.sources xs) a h)
    (one : ∀ x, h x ≤ H x + 1) (hit : ∃ x, Hit H h x)
    (patch : ∀ v ∈ L, Patch b xs H h (U v))
    (cf : ∀ x, Hit H h x ∨ (∃ v ∈ L, U v x) → B x ∨ E x)
    (eq : Exterior.Eventual B (fun x => Hit H h x ∨ ∃ v ∈ L, U v x)) :
    Exterior.Change (res b H) (Locked xs a H) B E := by
  let T (x) := Hit H h x ∨ ∃ v ∈ L, U v x
  obtain ⟨z,hz⟩ := hit
  obtain ⟨R,hR⟩ := eq
  refine ⟨T,⟨z,.inl hz⟩,⟨?_,R,fun x hx => (hR x hx).mp⟩,⟨R,hR⟩,?_⟩
  · intro x hx
    refine ⟨?_,cf x hx⟩
    rintro ⟨pin,e⟩
    rcases hx with hi|⟨v,hv,add⟩
    · have := cap x pin
      unfold Hit at hi
      omega
    · exact (patch v hv x add).1 pin
  · intro x hx
    rcases hx with hi|⟨v,hv,add⟩
    · apply quota_below (phys.1 x) (.inl hi) (by have := one x; unfold Hit at hi; omega)
      exact fun _ _ => Int.le_trans (Int.le_max_right ..) (hit_bound one (fun _ q => .inl q) _)
    · apply (patch v hv x add).2.mono
      exact fun y _ e => e.imp_right (fun hy => ⟨v,hv,hy⟩)

#print axioms patched_change
#print axioms TailLocal.no_change
end Arena.Pinned
