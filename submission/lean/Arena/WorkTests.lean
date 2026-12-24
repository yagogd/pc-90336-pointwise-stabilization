import Arena.WorkLevels
import Arena.WorkGround
import Arena.FinitePC
import Arena.FiniteStripEffective

/-! Primitive-recursive tests for finite total activity and for an
unbounded binary closure started from already active sites. -/

namespace Arena.Work
open Torus Arena.Finite Point

abbrev EscapeCode := List Site × Nat × Site × ShootCode

def success (z : Query) (u : Table) : Bool :=
  patchTest (raw z.1) (width z.1) (height z.1) z.2 ([],u)

def endless (z : Query) (w : EscapeCode) : Bool :=
  w.1.all (fun x => decide (0 < queryCount z (w.2.1,x))) &&
    shootTest [] (width z.1) (height z.1) 0 (fun x => raw z.1 x)
      (fun x => decide (x ∈ w.1)) w.2.2.1 w.2.2.2

theorem success_iff (z : Query) :
    FiniteWork (deposit (raw z.1) z.2) ↔ ∃ u, success z u = true := by
  let v : Field := fun _ => 0
  have reps : check (raw z.1) v (residuesBox (width z.1) (height z.1)) = true ↔
      Stabilizer (raw z.1) v :=
    check_reps (raw_axial z.1) (fun _ _ _ => rfl) (Nat.succ_pos _) (Nat.succ_pos _)
  have iff' (u : Table) : success z u = true ↔ Stabilizer (raw z.1) v ∧
      check (deposit (raw z.1) z.2) (overlay v u) (affected z.2 u) = true := by
    unfold success patchTest
    dsimp only
    rw [Bool.and_eq_true,← reps]
    rfl
  constructor
  · intro fin
    have zero := stable_zero (stable_of_finite (raw_axial z.1) (Nat.succ_pos _) fin)
    obtain ⟨w,hw,small⟩ := finite_iff_certificate.mp fin
    obtain ⟨l,hl⟩ := Exterior.Bounded.list small
    have eq : overlay v (tabulate w l) = w :=
      overlay_tabulate v w l (fun x h => Nat.eq_zero_of_not_pos (fun e => h ((hl x).mpr e)))
    refine ⟨_,(iff' (tabulate w l)).mpr ⟨zero,(check_affected _ zero _ _).mpr ?_⟩⟩
    rw [show (fun _ : Site => (0:Nat)) = v from rfl,eq]
    exact hw
  · rintro ⟨u,h⟩
    obtain ⟨zero,ok⟩ := (iff' u).mp h
    obtain ⟨R,hr⟩ := bounded_list (u.map Prod.fst)
    refine finite_of_certificate ⟨_,(check_affected _ zero _ _).mp ok,
      R,fun x hx => hr x (Classical.byContradiction (fun e => ?_))⟩
    change 0 < overlay v u x at hx
    simp [overlay,e,v] at hx

theorem endless_iff (z : Query) (hb : Stable (raw z.1))
    (pc : ¬ InfiniteAt (deposit (raw z.1) z.2) O) :
    (¬ FiniteWork (deposit (raw z.1) z.2)) ↔ ∃ w, endless z w = true := by
  have hp : 0 < width z.1 := Nat.succ_pos _
  have hq : 0 < height z.1 := Nat.succ_pos _
  have uni := (uniform_periodic (raw_axial z.1) hp hq [] 0).map (fun n => (n:Int))
  have test (l : List Site) (t : Nat) (Y : Site) :
      (∃ w, endless z (l,t,Y,w) = true) ↔
      (∀ x ∈ l, 0 < count (deposit (raw z.1) z.2) t x) ∧
      Shoots (fun x => raw z.1 x) (fun x => x ∈ l) Y := by
    have eq := shootTest_iff (A := fun x => decide (x ∈ l)) (Y := Y) hp hq uni
    simp only [decide_eq_true_eq] at eq
    constructor
    · rintro ⟨w,ok⟩
      have pair := Bool.and_eq_true_iff.mp ok
      refine ⟨?_,eq.mpr ⟨w,pair.2⟩⟩
      have live : ∀ x ∈ l, decide (0 < queryCount z (t,x)) = true :=
        List.all_eq_true.mp pair.1
      exact fun x hx => of_decide_eq_true (live x hx)
    · rintro ⟨live,growth⟩
      obtain ⟨w,hw⟩ := eq.mp growth
      refine ⟨w,Bool.and_eq_true_iff.mpr ⟨?_,hw⟩⟩
      exact List.all_eq_true.mpr (fun x hx => decide_eq_true (live x hx))
  rw [infinite_iff_pump (raw_axial z.1) hb hp hq pc]
  constructor
  · rintro ⟨l,t,Y,a⟩
    obtain ⟨w,hw⟩ := (test l t Y).mpr a
    exact ⟨_,hw⟩
  · rintro ⟨⟨l,t,Y,w⟩,h⟩
    exact ⟨l,t,Y,(test l t Y).mp ⟨w,h⟩⟩

theorem success_pr : Primrec₂ success :=
  patchTest_pr (weaken (weaken raw_pr))
    (width_pr.comp (Primrec.fst.comp Primrec.fst))
    (height_pr.comp (Primrec.fst.comp Primrec.fst))
    (Primrec.snd.comp Primrec.fst) ((Primrec.const []).pair Primrec.snd)

theorem endless_pr : Primrec₂ endless := by
  have hl : Primrec (fun a : Query × EscapeCode => a.2.1) := Primrec.fst.comp Primrec.snd
  have ht : Primrec (fun a : Query × EscapeCode => a.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hs : Primrec (fun a : Query × EscapeCode => a.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hb : Primrec₂ (fun a : Query × EscapeCode => fun x => (raw a.1.1 x : Int)) :=
    cast_pr.comp (weaken (weaken raw_pr))
  have seeds : Primrec₂ (fun a : Query × EscapeCode => fun x => decide (x ∈ a.2.1)) :=
    (mem_pr.comp Primrec.snd (hl.comp Primrec.fst)).decide
  unfold Primrec₂ endless
  apply Primrec.and.comp _ (shootTest_pr (Primrec.const [])
    (width_pr.comp (Primrec.fst.comp Primrec.fst)) (height_pr.comp (Primrec.fst.comp Primrec.fst))
    (Primrec.const 0) hb seeds (Primrec.fst.comp hs) (Primrec.snd.comp hs))
  apply Primrec.list_all hl
  exact (Primrec.nat_lt.comp (Primrec.const 0) (queryCount_primrec.comp
    (Primrec.fst.comp Primrec.fst) ((ht.comp Primrec.fst).pair Primrec.snd))).decide

end Arena.Work
