import Arena.FiniteBasisDone
import Arena.WordsFair

/-!
Direct readings of the two questions. Each addition is finite on the
physical lattice. A site may topple finitely often even if infinitely many
distinct sites topple. In the first theorem one can demand a single legal
history for all thresholds, or quantify over every fair one.
-/
namespace Arena
open Torus

theorem levine_original :
    Primrec Alt.solve ∧ ∀ a : Input,
      (Alt.solve a = true ↔ ∃ m : Nat, 0 < m ∧
        ∀ H : History (add (background a) O m), H.Fair →
          ∀ x : Site, ∀ k : Nat, ∃ t, k ≤ visits (H.trace t) x) ∧
      (Alt.solve a = false ↔ ∀ m : Nat, 0 < m →
        (∀ x : Site, ∃ B, ∀ w, Legal (add (background a) O m) w → visits w x ≤ B) ∧
        ∃ x : Site, ∀ w, Legal (add (background a) O m) w → visits w x = 0) := by
  refine ⟨levine_primrec.1,fun a => ?_⟩
  have yes := Alt.solve_iff a
  constructor
  · rw [yes]
    simp only [Explosive,explodes_iff_every_fair_history]
  rw [Bool.eq_false_iff,ne_eq,yes]
  constructor
  · intro hn m hm
    obtain ⟨bounded,x,zero⟩ := (levine_dichotomy (add (background a) O m)).resolve_left
      (fun he => hn ⟨m,hm,he⟩)
    constructor
    · intro y
      obtain ⟨B,hB⟩ := bounded y
      exact ⟨B,fun w hw => Nat.le_trans (hw.le_count_length y) (hB w.length)⟩
    · exact ⟨x,fun w hw => Nat.eq_zero_of_le_zero ((zero _).symm ▸ hw.le_count_length x)⟩
  · rintro robust ⟨m,hm,ex⟩
    obtain ⟨x,hx⟩ := (robust m hm).2
    obtain ⟨w,hw,one⟩ := (wordInfiniteAt_iff _ _).mpr (ex x) 1
    rw [hx w hw] at one
    exact Nat.not_succ_le_zero _ one

/-- All finitely supported nonnegative additions, including the zero one,
and only these, are encoded by lists. Nothing is repeated periodically. -/
theorem deposit_coverage (σ : Field) :
    (∃ S : List Site, ∀ x, σ x ≠ 0 → x ∈ S) ↔
      ∃ xs : List (Site × Nat), deposit (fun _ => 0) xs = σ := by
  constructor
  · rintro ⟨S,hS⟩
    induction S generalizing σ with
    | nil =>
      exact ⟨[],funext fun x => (Classical.byContradiction
        (fun h => List.not_mem_nil (hS x h)) : σ x = 0).symm⟩
    | cons x S ih =>
      let τ : Field := fun y => if y = x then 0 else σ y
      have hτ (y : Site) (h : τ y ≠ 0) : y ∈ S := by
        by_cases e : y = x
        · simp [τ,e] at h
        · exact (List.mem_cons.mp (hS y (by simpa [τ,e] using h))).resolve_left e
      obtain ⟨l,hl⟩ := ih τ hτ
      refine ⟨(x,σ x)::l,?_⟩
      rw [deposit,hl]
      funext y
      by_cases e : y = x <;> simp [add,τ,e]
  · rintro ⟨xs,rfl⟩
    refine ⟨xs.map Prod.fst,fun x h => ?_⟩
    apply Classical.byContradiction
    intro hn
    exact h (deposit_outside _ xs x (fun a m e => hn (List.mem_map.mpr ⟨a,m,e⟩)))

/-- The positive-threshold convention of Lupercio, §9. -/
theorem all_positive_iff (b : Field) (q : Site) :
    (∀ k : Nat, 1 ≤ k → ∃ w, Legal b w ∧ k ≤ visits w q) ↔ InfiniteAt b q := by
  rw [← wordInfiniteAt_iff]
  constructor
  · intro h k
    cases k with
    | zero => exact ⟨[],.nil,Nat.zero_le _⟩
    | succ k => exact h _ (Nat.succ_pos k)
  · exact fun h k _ => h k

/-- In §9 the requested bit is infinite activity at the supplied site,
the complement of the bit of PC-90336. -/
theorem lupercio_site :
    ∃ d : Query × Site → Bool, Computable d ∧ ∀ z,
      (d z = true ↔ ∀ k : Nat, 1 ≤ k → ∃ w,
        Legal (deposit (raw z.1.1) z.1.2) w ∧ k ≤ visits w z.2) := by
  obtain ⟨d,hd,correct⟩ := lupercio
  refine ⟨fun z => !(d z.1),Primrec.not.to_comp.comp (hd.comp Computable.fst),fun z => ?_⟩
  rw [Bool.not_eq_true',Bool.eq_false_iff,ne_eq,correct,not_not,all_positive_iff]
  exact ⟨fun h => propagates h _,fun h => propagates h _⟩

open Encodable in
theorem lupercio_site_machine :
    ∃ c : Nat.Partrec.Code, ∀ z : Query × Site,
      ∃ r : Bool, (∃ t, Nat.Partrec.Code.evaln t c (encode z) = some (encode r)) ∧
        (∀ t y, Nat.Partrec.Code.evaln t c (encode z) = some y → y = encode r) ∧
        (r = true ↔ ∀ k : Nat, 1 ≤ k → ∃ w,
          Legal (deposit (raw z.1.1) z.1.2) w ∧ k ≤ visits w z.2) := by
  obtain ⟨d,hd,correct⟩ := lupercio_site
  obtain ⟨c,exec⟩ := bool_machine hd
  exact ⟨c,fun z => ⟨d z,(exec z).1,(exec z).2,correct z⟩⟩

#print axioms levine_original
#print axioms deposit_coverage
#print axioms lupercio_site
#print axioms lupercio_site_machine
end Arena
