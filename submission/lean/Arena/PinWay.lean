import Arena.PinNoFront
import Arena.PinQuota

/-! Three ways of reaching a cut. The first is a bounded-width pull
for a zero slope. The second pulls through a paid or a clear side.
The third uses a single reverse offer with transverse cost. -/
namespace Arena.Pinned
open Arena.Point Arena.Slope

def Way (c : Field) (p q : Nat) (f : Signed) (X Y : Site) (B : Nat) : Prop :=
  (∀ x, Alt.Escape c B (neg X) Y x) ∨
  (Coercive (Cone X Y) f X ∧ ¬ReverseOffer c p q X Y true ∧
    (Coercive (Cone X Y) f Y ∨ ¬FullFront c X)) ∨
  (Coercive (Cone X Y) f Y ∧ ¬FullFront c Y ∧ ¬ReverseOffer c p q X Y false)

variable {b c a : Field} {xs : List (Site × Nat)} {H h f : Signed}
  {p q D J B C R : Nat} {X Y z : Site} {i j A m L M : Int}

theorem Way.pull (way : Way c p q f X Y B) (phase : PhaseData b c p q f)
    (det : determinant X Y ≠ 0) (sf : SlopeBound f J) (good : Good b H)
    (phys : Physical b h) (le : ∀ x, h x ≤ H x+1) (hit : h z - f z = m+1)
    (tall : L+armBudget p q Y+radius Y+B ≤ projection Y z)
    (across : Crosses H f m X Y i A L) (up : A ≤ L) (big : (R:Int) ≤ L) :
    ArmTo (Crest (fun x => max (H x) (h x)) f (m+1)) X Y z i A := by
  let Q := Point.Contact (Cone X Y) f h R (m+1)
  have inc : ∀ x, L ≤ projection Y x → (R:Int) ≤ projection X x →
      h x - f x = m+1 → Q x := fun _ hy hx e => ⟨⟨hx,by omega⟩,e⟩
  rcases way with strip|⟨cost,block,side⟩|⟨cost,no,block⟩
  · exact pull_free phase strip good phys le hit (by omega) across up
  · have cap : Capped Q X := cost.contacts (cone_nested _ _) phys.2 _ _
    have ax : Point.Axis c Q X Y true R :=
      ⟨fun _ => cap.mono (fun _ e => e.1),fun e => by contradiction⟩
    rcases side with cy|no
    · exact pull_competitor phase det sf cy block ax big inc phys le hit (by omega) up
        across.no_trap
    have ay : Point.Axis c Q Y X false R :=
      ⟨fun e => by contradiction,fun _ => ⟨cap,no⟩⟩
    apply pull_outer phase (det_nz det) no block ax ay big inc phys.1
      (fun _ => Int.le_max_right ..) hit (by omega) up
    exact fun _ trap tx => trap_of_excess across.no_trap (fun _ => Int.le_max_left ..)
      (fun x => by have := le x; omega) trap tx
  · have ax : Point.Axis c Q X Y false R :=
      ⟨fun e => by contradiction,fun _ =>
        ⟨cost.contacts (cone_nested _ _) phys.2 _ _,no⟩⟩
    exact pull_competitor phase det sf cost block ax big inc phys le hit (by omega) up
      across.no_trap

/-- The escape test alone already excludes a half-fort with inward
normal X. In particular no independent recurrence test is necessary. -/
theorem clear_of_strip (strip : ∀ x, Alt.Escape c B (neg X) Y x) :
    ¬FullFront c X := by
  rintro ⟨T,k,_,fort,low,_⟩
  obtain ⟨x,hx⟩ := fort.1
  obtain ⟨z,hz,_,large⟩ := strip x (fun y => T y = true) hx (fun _ hy _ => quota_fort fort hy)
    (projection X x - k + 1)
  rw [projection_neg,projection_neg] at large
  have := low z hz
  omega

theorem Way.cross (way : Way c p q f X Y B)
    (phase : PhaseData b c p q f) (rec' : Recurrent c)
    (env : Finite.PinnedEnvelope b (Finite.sources xs) a H)
    (det : determinant X Y ≠ 0) (hd : GradientBound b D) (sf : SlopeBound f J)
    (fixed : Fixed H f m X Y) (i A : Int) :
    ∃ L, Crosses H f m X Y i A L := by
  rcases way with strip|⟨_,block,cost|no⟩|⟨cost,_,block⟩
  · exact cross_clear phase rec' env det hd sf fixed (clear_of_strip strip) i A
  · exact cross_positive phase env cost det hd sf fixed block i A
  · exact cross_clear phase rec' env det hd sf fixed no i A
  · exact cross_positive phase env cost det hd sf fixed block i A

#print axioms Way.pull
#print axioms Way.cross
end Arena.Pinned
