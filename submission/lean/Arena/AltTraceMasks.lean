import Arena.AltTraceShape
import Arena.FiniteTables

/-! Exhaustive finite tail masks. Only the bits inside the selected
forward lanes can be added to the prescribed base mask. -/
namespace Arena.Alt.Trace
open Arena.Point Arena.Slope Arena.Finite

abbrev Rays := List (Site × Site)

def names (ns : List Site) (rs : Rays) :=
  ns ++ (rs.map Prod.fst ++ rs.map Prod.snd)

def factors (rs : Rays) :=
  rs.foldr (fun r k => max 1 (projection r.1 r.1).natAbs * k) 1

def period (P Q : Nat) (rs : Rays) := P*Q*factors rs

def depth (D A : Nat) := D+A+1

def lanes (A : Nat) (rs : Rays) (x : Site) : Bool :=
  rs.any fun r => decide ((projection r.2 x).natAbs ≤ A) && decide (0 ≤ projection r.1 x)

def maskTables (ns : List Site) (P Q D A : Nat) (rs : Rays) : List Table :=
  tables 1 (fortSquare (atlasBound (names ns rs) (period P Q rs) (period P Q rs) (depth D A)))

def mask (ns : List Site) (P Q D A : Nat) (rs : Rays) (base : Region) (t : Table) : Region :=
  fun x => base x || (lanes A rs x &&
    decide (0 < atlasRead (names ns rs) (period P Q rs) (period P Q rs) (depth D A) t x))

def Profile (ns : List Site) (P Q D A : Nat) (rs : Rays) {α : Type} (h : Site → α) : Prop :=
  Uniform (names ns rs) (period P Q rs) (period P Q rs) (depth D A) h

variable {ns : List Site} {rs : Rays} {P Q D A : Nat} {X Y x y : Site}
    {base : Region} {t : Table}

theorem factors_pos (rs : Rays) : 0 < factors rs := by
  induction rs with
  | nil => exact Nat.zero_lt_one
  | cons r rs ih => exact Nat.mul_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left _ _)) ih

theorem period_pos (hp : 0 < P) (hq : 0 < Q) (rs : Rays) : 0 < period P Q rs :=
  Nat.mul_pos (Nat.mul_pos hp hq) (factors_pos rs)

theorem period_left (P Q : Nat) (rs : Rays) : P ∣ period P Q rs :=
  Nat.dvd_trans (Nat.dvd_mul_right _ Q) (Nat.dvd_mul_right _ (factors rs))

theorem period_right (P Q : Nat) (rs : Rays) : Q ∣ period P Q rs :=
  Nat.dvd_trans (Nat.dvd_mul_left _ P) (Nat.dvd_mul_right _ (factors rs))

theorem factor_mem (r : Site × Site) (mem : r ∈ rs) :
    max 1 (projection r.1 r.1).natAbs ∣ factors rs := by
  induction rs with
  | nil => contradiction
  | cons s rs ih =>
    rcases List.mem_cons.mp mem with e|e
    · subst s; exact Nat.dvd_mul_right _ (factors rs)
    · exact Nat.dvd_trans (ih e) (Nat.dvd_mul_left _ _)

theorem period_ray (mem : (X,Y) ∈ rs) (nx : X ≠ O) (P Q : Nat) :
    (P*Q)*(projection X X).natAbs ∣ period P Q rs := by
  have div : max 1 (projection X X).natAbs ∣ factors rs := factor_mem _ mem
  rw [Nat.max_eq_right (by have := self_pos nx; omega)] at div
  exact Nat.mul_dvd_mul_left _ div

theorem profile_base {α : Type} {h : Site → α} (hp : 0 < P) (hq : 0 < Q)
    (u : Uniform ns P Q D h) (A : Nat) (rs : Rays) :
    Profile ns P Q D A rs h :=
  (u.period (period_pos hp hq rs) (period_pos hp hq rs) (period_left P Q rs)
    (period_right P Q rs)).enlarge (List.subset_append_left _ _) (by unfold depth; omega)

theorem lanes_iff : lanes A rs x = true ↔ ∃ r ∈ rs, Lane r.1 r.2 A x := by
  simp only [lanes,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,Lane]

theorem name_fst {r : Site × Site} (mem : r ∈ rs) (ns : List Site) : r.1 ∈ names ns rs :=
  List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨r,mem,rfl⟩))

theorem name_snd {r : Site × Site} (mem : r ∈ rs) (ns : List Site) : r.2 ∈ names ns rs :=
  List.mem_append_right _ (List.mem_append_right _ (List.mem_map.mpr ⟨r,mem,rfl⟩))

theorem same_lane {r : Site × Site} (mem : r ∈ rs)
    (same : Same (names ns rs) P Q (depth D A) x y) :
    Lane r.1 r.2 A x ↔ Lane r.1 r.2 A y := by
  have s := uniform_strip (M:=A) same (name_snd mem ns) (by unfold depth; omega)
  have f := (uniform_clip (r:=0) same (name_fst mem ns) (by unfold depth; omega)).1
  exact and_congr s f

theorem lanes_profile (ns : List Site) (P Q D A : Nat) (rs : Rays) :
    Profile ns P Q D A rs (lanes A rs) := by
  intro x y same
  apply Bool.eq_iff_iff.mpr
  rw [lanes_iff,lanes_iff]
  exact ⟨fun ⟨r,e,h⟩ => ⟨r,e,(same_lane e same).mp h⟩,
    fun ⟨r,e,h⟩ => ⟨r,e,(same_lane e same).mpr h⟩⟩

theorem mask_profile (hp : 0 < P) (hq : 0 < Q) (u : Uniform ns P Q D base)
    (A : Nat) (rs : Rays) (t : Table) : Profile ns P Q D A rs (mask ns P Q D A rs base t) := by
  intro x y same
  unfold mask
  rw [profile_base hp hq u A rs x y same,lanes_profile ns P Q D A rs x y same,
    atlasRead_atlas _ _ _ _ t x y same]

theorem mask_includes (e : base x = true) : mask ns P Q D A rs base t x = true := by
  simp [mask,e]

theorem mask_restricted (ne : mask ns P Q D A rs base t x ≠ base x) :
    ∃ r ∈ rs, Lane r.1 r.2 A x := by
  apply lanes_iff.mp
  apply Bool.eq_true_of_not_eq_false
  intro e; exact ne (by simp [mask,e])

end Arena.Alt.Trace
