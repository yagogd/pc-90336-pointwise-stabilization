import Arena.Runtime

/-! A joint consequence. Given a stable periodic background, compute
the least positive explosive mass, using 0 to report that no such mass
exists. The Levine decision makes the subsequent minimization total. -/
namespace Arena.Runtime
open Arena.Torus

def triggered (a : Input) (n : Nat) : Bool :=
  !restrictPC pc (a,[(O,n+1)])

theorem triggered_computable : Computable₂ triggered := by
  have pair : Primrec (fun z : Input × Nat => (z.1,[(O,z.2+1)])) :=
    Primrec.fst.pair (Primrec.list_cons.comp ((Primrec.const O).pair
      (Primrec.succ.comp Primrec.snd)) (Primrec.const []))
  exact Primrec.not.to_comp.comp ((restrictPC_computable pc_computable).comp pair.to_comp)

theorem triggered_iff (a : Input) (n : Nat) :
    triggered a n = true ↔ Explodes (add (background a) O (n+1)) := by
  unfold triggered
  rw [Bool.not_eq_true',Bool.eq_false_iff,ne_eq,restrictPC_correct pc_correct,not_not]
  exact ⟨propagates,fun h => h O⟩

def stopped (a : Input) (n : Nat) := !levine a || triggered a n

theorem stopped_computable : Computable₂ stopped :=
  Primrec.or.to_comp.comp (Primrec.not.to_comp.comp (levine_primrec.1.to_comp.comp Computable.fst))
    triggered_computable

theorem stop_exists (a : Input) : ∃ n, stopped a n = true := by
  cases h : levine a
  · exact ⟨0,by simp [stopped,h]⟩
  · obtain ⟨m,hm,ex⟩ := (levine_iff a).mp h
    cases m with
    | zero => contradiction
    | succ n => exact ⟨n,(Bool.or_eq_true _ _).mpr (.inr ((triggered_iff _ _).mpr ex))⟩

def firstIndex (a : Input) := Nat.find (stop_exists a)

theorem firstIndex_computable : Computable firstIndex := by
  have hr := Partrec.rfind (p:=fun a n => Part.some (stopped a n)) stopped_computable.partrec.to₂
  apply hr.of_eq_tot
  intro a
  apply Nat.mem_rfind.mpr
  constructor
  · simp [firstIndex,Nat.find_spec (stop_exists a)]
  · intro m hm
    have e := Bool.eq_false_iff.mpr (Nat.find_min (stop_exists a) hm)
    simp [e]

def threshold (a : Input) : Nat := bif levine a then firstIndex a + 1 else 0

theorem threshold_computable : Computable threshold :=
  Computable.cond levine_primrec.1.to_comp (Primrec.succ.to_comp.comp firstIndex_computable)
    (Computable.const 0)

theorem threshold_positive (a : Input) : 0 < threshold a ↔ Explosive (background a) := by
  rw [← levine_iff]
  unfold threshold
  cases levine a <;> simp

theorem threshold_exact (a : Input) (m : Nat) (hm : 0 < m) :
    WordExplodes (add (background a) O m) ↔ 0 < threshold a ∧ threshold a ≤ m := by
  rw [wordExplodes_iff]
  cases m with
  | zero => contradiction
  | succ n =>
    cases h : levine a
    · exact iff_of_false (fun ex => Bool.false_ne_true
        (h.symm.trans ((levine_iff a).mpr ⟨_,hm,ex⟩))) (by simp [threshold,h])
    · simp only [threshold,h,Bool.cond_true,Nat.succ_pos,true_and,Nat.succ_le_succ_iff]
      constructor
      · intro ex
        apply Nat.find_min' (stop_exists a)
        exact (Bool.or_eq_true _ _).mpr (.inr ((triggered_iff a n).mpr ex))
      · intro hn
        have ok : triggered a (firstIndex a) = true := by
          simpa [stopped,h,firstIndex] using Nat.find_spec (stop_exists a)
        have ex := (triggered_iff _ _).mp ok
        have le (x : Site) : add (background a) O (firstIndex a+1) x ≤
            add (background a) O (n+1) x := by
          unfold add
          split <;> omega
        intro x k
        obtain ⟨t,ht⟩ := ex x k
        exact ⟨t,Nat.le_trans ht (count_le le t x)⟩

#print axioms threshold_computable
#print axioms threshold_positive
#print axioms threshold_exact
end Arena.Runtime
