import Arena.Questions

/-!
AUDIT FILE 6.  `Computable` in the statement is a genuine restriction:
some Boolean function of requests is NOT `Computable`, with the very same
instances that occur in `PC90336`.  (Diagonal argument over Mathlib's codes.)
-/
open Arena.Questions Nat.Partrec
namespace AuditComputable

/-- Diagonal bit: does the n-th program output "false" on input n? -/
noncomputable def diag (n : Nat) : Bool :=
  @decide (0 ∈ (Denumerable.ofNat Code n).eval n) (Classical.propDecidable _)

theorem diag_not : ¬ Computable diag := by
  intro h
  unfold Computable Partrec at h
  obtain ⟨c,hc⟩ := Code.exists_code.mp h
  have val (n : Nat) : c.eval n = Part.some (Encodable.encode (diag n)) := by
    rw [hc]; simp
  have at' := val (Encodable.encode c)
  have key : diag (Encodable.encode c) = true ↔ diag (Encodable.encode c) = false := by
    constructor
    · intro e
      have m : 0 ∈ (Denumerable.ofNat Code (Encodable.encode c)).eval (Encodable.encode c) := by
        simpa only [diag, decide_eq_true_eq] using e
      rw [Denumerable.ofNat_encode, at', e] at m
      simp at m
    · intro e
      have m : 0 ∈ (Denumerable.ofNat Code (Encodable.encode c)).eval (Encodable.encode c) := by
        rw [Denumerable.ofNat_encode, at', e]; simp
      simpa only [diag, decide_eq_true_eq] using m
  cases e : diag (Encodable.encode c) <;> simp [e] at key

theorem some_request_function_not_computable : ∃ g : Request → Bool, ¬ Computable g := by
  refine ⟨fun z => diag z.1.1,fun h => diag_not ?_⟩
  have emb : Computable (fun n : Nat => (((n,1,[]),[]) : Request)) :=
    (Computable.id.pair (Computable.const (1,[]))).pair (Computable.const [])
  exact h.comp emb

#print axioms some_request_function_not_computable
end AuditComputable
