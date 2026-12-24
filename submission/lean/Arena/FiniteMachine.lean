import Arena.TorusEffective
import Arena.Target

/-! Exact machine semantics of PC-90336. The word and parallel-round
readings concern the infinite physical grid. Stabilization times below
depend on the observed site. The bound on counts is uniform. -/

namespace Arena.Torus

open Encodable

theorem bool_machine {α : Type} [Primcodable α] {d : α → Bool} (hd : Computable d) :
    ∃ c : Nat.Partrec.Code, ∀ z : α,
      (∃ t, Nat.Partrec.Code.evaln t c (encode z) = some (encode (d z))) ∧
      ∀ t y, Nat.Partrec.Code.evaln t c (encode z) = some y → y = encode (d z) := by
  unfold Computable Partrec at hd
  obtain ⟨c,hc⟩ := Nat.Partrec.Code.exists_code.mp hd
  refine ⟨c,fun z => ?_⟩
  have he : c.eval (encode z) = Part.some (encode (d z)) := by
    rw [hc]
    simp only [Encodable.encodek]
    simp
  constructor
  · have hm : encode (d z) ∈ c.eval (encode z) := by simp [he]
    exact Nat.Partrec.Code.evaln_complete.mp hm
  · intro t y hy
    have hm : y ∈ c.eval (encode z) := Nat.Partrec.Code.evaln_sound (k:=t) hy
    simpa [he] using hm

theorem pc_machine_of_problem (pc : PCProblem raw) :
    ∃ c : Nat.Partrec.Code, ∀ z : Query,
      ∃ r : Bool, (∃ t, Nat.Partrec.Code.evaln t c (encode z) = some (encode r)) ∧
        (∀ t y, Nat.Partrec.Code.evaln t c (encode z) = some y → y = encode r) ∧
        (r = true ↔ ¬ ∀ k : Nat,
          ∃ w, Legal (deposit (raw z.1) z.2) w ∧ k ≤ visits w O) := by
  obtain ⟨d,hd,correct⟩ := pc
  obtain ⟨c,exec⟩ := bool_machine hd
  exact ⟨c,fun z => ⟨d z,(exec z).1,(exec z).2,
    (correct z).trans (not_congr (wordInfiniteAt_iff _ _).symm)⟩⟩

theorem pc_words_at (b : Field) (x : Site) :
    (¬ InfiniteAt b O) ↔ ¬ ∀ k : Nat, ∃ w, Legal b w ∧ k ≤ visits w x :=
  not_congr ((show InfiniteAt b O ↔ InfiniteAt b x from
    ⟨fun h => propagates h x,fun h => propagates h O⟩).trans (wordInfiniteAt_iff b x).symm)

theorem pc_rounds_at (b : Field) (x : Site) :
    (¬ InfiniteAt b O) ↔ ∃ T : Nat, ∀ t ≥ T, count b t x = count b T x := by
  constructor
  · intro h
    obtain ⟨T,ht⟩ := bound_exists (b:=b) (x:=x) (fun inf => h (propagates inf O))
    exact ⟨T,fun t hT => Nat.le_antisymm (ht t) (count_mono b hT x)⟩
  · rintro ⟨T,ht⟩ inf
    obtain ⟨t,h⟩ := propagates inf x (count b T x + 1)
    rcases Nat.le_total t T with low|high
    · exact Nat.not_succ_le_self _ (Nat.le_trans h (count_mono b low x))
    rw [ht t high] at h
    exact Nat.not_succ_le_self _ h

theorem pc_heights_at (b : Field) (x : Site) :
    (¬ InfiniteAt b O) ↔ ∃ T : Nat, ∀ t ≥ T, state b t x ≤ 3 := by
  rw [pc_rounds_at b x]
  have next (t : Nat) : count b (t+1) x = count b t x ↔ state b t x ≤ 3 := by
    have bal := balance b t x
    rw [count,step]
    unfold enabled
    split <;> omega
  constructor
  · rintro ⟨T,ht⟩
    exact ⟨T,fun t hT => (next t).mp ((ht _ (Nat.le_succ_of_le hT)).trans (ht t hT).symm)⟩
  · rintro ⟨T,ht⟩
    refine ⟨T,fun t hT => ?_⟩
    induction hT with
    | refl => rfl
    | step h ih => exact ((next _).mpr (ht _ h)).trans ih

theorem pc_word_bound (a : Input) (xs : List (Site × Nat)) :
    (¬ InfiniteAt (deposit (raw a) xs) O) ↔
      ∃ B, ∀ x w, Legal (deposit (raw a) xs) w → visits w x ≤ B := by
  rw [pc_uniform]
  constructor
  · rintro ⟨B,h⟩
    exact ⟨B,fun x w hw => Nat.le_trans (hw.le_count_length x) (h x w.length)⟩
  · rintro ⟨B,h⟩
    refine ⟨B,fun x t => ?_⟩
    obtain ⟨w,hw,_,eq⟩ := realize_count (deposit (raw a) xs) t [x]
    rw [← eq x (by simp)]
    exact h x w hw

/-- All readings are certified simultaneously for the very same output. -/
theorem pc_machine_full (pc : PCProblem raw) :
    ∃ c : Nat.Partrec.Code, ∀ z : Query,
      let b := deposit (raw z.1) z.2
      ∃ r : Bool, (∃ t, Nat.Partrec.Code.evaln t c (encode z) = some (encode r)) ∧
        (∀ t y, Nat.Partrec.Code.evaln t c (encode z) = some y → y = encode r) ∧
        (r = true ↔ ∃ B, ∀ x w, Legal b w → visits w x ≤ B) ∧
        (r = true ↔ ∃ B, ∀ x t, count b t x ≤ B) ∧
        (r = false ↔ ∀ x : Site, ∀ k : Nat, ∃ w, Legal b w ∧ k ≤ visits w x) ∧
        (∀ x : Site, r = true ↔ ¬ ∀ k : Nat, ∃ w, Legal b w ∧ k ≤ visits w x) ∧
        (∀ x : Site, r = true ↔ ∃ T : Nat, ∀ t ≥ T, count b t x = count b T x) ∧
        (∀ x : Site, r = true ↔ ∃ T : Nat, ∀ t ≥ T, state b t x ≤ 3) := by
  obtain ⟨d,hd,correct⟩ := pc
  obtain ⟨c,exec⟩ := bool_machine hd
  refine ⟨c,fun z => ⟨d z,(exec z).1,(exec z).2,
    (correct z).trans (pc_word_bound _ _),(correct z).trans (pc_uniform _ _),?_,
    fun x => (correct z).trans (pc_words_at _ x),fun x => (correct z).trans (pc_rounds_at _ x),
    fun x => (correct z).trans (pc_heights_at _ x)⟩⟩
  rw [Bool.eq_false_iff, ne_eq,correct z,not_not]
  exact (show InfiniteAt (deposit (raw z.1) z.2) O ↔ Explodes (deposit (raw z.1) z.2)
    from ⟨propagates,fun h => h O⟩).trans (wordExplodes_iff _).symm

#print axioms pc_machine_of_problem
#print axioms pc_machine_full

end Arena.Torus
