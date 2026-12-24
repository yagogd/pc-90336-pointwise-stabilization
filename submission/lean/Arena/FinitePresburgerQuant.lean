import Arena.FinitePresburgerRel

/-! Free indices may depend on the input. Quantifier blocks bind all the
indices from an input list, without requiring the list to be duplicate-free.
The list operations also compile arbitrary input-dependent families. -/

namespace Arena.Presburger

variable {α β : Type} [Primcodable α] [Primcodable β] {P : α → Env → Prop}
  {i : α → Nat} {is : α → List Nat} {ρ : α → Env} {p : α → Prop}
  {xs : α → List β} {R : α × β → Env → Prop} {e : α × β → Env → Int}

theorem Rel.existsInt (hp : Rel P) (hi : Primrec i) :
    Rel (fun z σ => ∃ x, P z (put σ (i z) x)) := by
  obtain ⟨s,hs,eq⟩ := hp
  exact ⟨_,project_pr.comp hi hs,fun z σ => by simp only [sat_project,eq]⟩

theorem Rel.forallInt (hp : Rel P) (hi : Primrec i) :
    Rel (fun z σ => ∀ x, P z (put σ (i z) x)) :=
  (hp.not.existsInt hi).not.congr (fun _ _ => by simp)

theorem Rel.existsAt (hp : Rel P) (i : Nat) :
    Rel (fun z σ => ∃ x, P z (put σ i x)) := hp.existsInt (Primrec.const i)

theorem Rel.forallAt (hp : Rel P) (i : Nat) :
    Rel (fun z σ => ∀ x, P z (put σ i x)) := hp.forallInt (Primrec.const i)

theorem Rel.existsMany (hp : Rel P) (hi : Primrec is) :
    Rel (fun z σ => ∃ τ, P z (patch σ (is z) τ)) := by
  obtain ⟨s,hs,eq⟩ := hp
  exact ⟨_,projectMany_pr.comp hi hs,fun z σ => by simp only [sat_projectMany,eq]⟩

theorem Rel.forallMany (hp : Rel P) (hi : Primrec is) :
    Rel (fun z σ => ∀ τ, P z (patch σ (is z) τ)) :=
  (hp.not.existsMany hi).not.congr (fun _ _ => by simp)

theorem Rel.eval (hp : Rel P) (hr : Primrec₂ ρ) : PrimrecPred (fun z => P z (ρ z)) := by
  obtain ⟨s,hs,eq⟩ := hp
  exact (Primrec.eq.comp (test_pr hs hr) (Primrec.const true)).of_eq
    (fun z => test_iff.trans (eq z _))

theorem Rel.primrec (hp : Rel (fun z _ => p z)) : PrimrecPred p :=
  hp.eval (Primrec₂.const 0)

theorem Rel.decide (hp : Rel (fun z _ => p z)) :
    ∃ t : α → Bool, Primrec t ∧ ∀ z, t z = true ↔ p z := by
  obtain ⟨s,hs,eq⟩ := hp
  exact ⟨_,evaluate_pr.comp hs,fun z => evaluate_iff.trans (eq z _)⟩

theorem Rel.existsEnv (hp : Rel P) : PrimrecPred (fun z => ∃ σ, P z σ) := by
  obtain ⟨s,hs,eq⟩ := hp
  exact (Primrec.eq.comp (feasible_pr.comp hs) (Primrec.const true)).of_eq
    (fun z => feasible_iff.trans (exists_congr (eq z)))

theorem Rel.forallEnv (hp : Rel P) : PrimrecPred (fun z => ∀ σ, P z σ) :=
  hp.not.existsEnv.not.of_eq (fun _ => by simp)

def every (ts : List Formula) : Formula := ts.foldr both truth
def someOf (ts : List Formula) : Formula := ts.foldr List.append []
def sumForms (ts : List Form) : Form := ts.foldr Linear.add (Linear.const 0)

theorem every_pr : Primrec every := by
  have h : Primrec₂ (fun (_ : List Formula) (a : Formula × Formula) => both a.1 a.2) :=
    both_pr.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr Primrec.id (Primrec.const truth) h

theorem someOf_pr : Primrec someOf := by
  have h : Primrec₂ (fun (_ : List Formula) (a : Formula × Formula) => a.1 ++ a.2) :=
    Primrec.list_append.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr Primrec.id (Primrec.const []) h

theorem sumForms_pr : Primrec sumForms := by
  have h : Primrec₂ (fun (_ : List Form) (a : Form × Form) => Linear.add a.1 a.2) :=
    Linear.add_pr.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr Primrec.id (Primrec.const (Linear.const 0)) h

theorem sat_every (ts : List Formula) (σ : Env) :
    Sat (every ts) σ ↔ ∀ s ∈ ts, Sat s σ := by
  induction ts with
  | nil => simp [every]
  | cons s ts ih =>
    change Sat (both s (every ts)) σ ↔ _
    rw [sat_both,ih,List.forall_mem_cons]

theorem sat_someOf (ts : List Formula) (σ : Env) :
    Sat (someOf ts) σ ↔ ∃ s ∈ ts, Sat s σ := by
  induction ts with
  | nil => simp [someOf]
  | cons s ts ih =>
    change Sat (s ++ someOf ts) σ ↔ _
    rw [sat_append,ih]
    simp [or_and_right,exists_or]

theorem value_sumForms (ts : List Form) (σ : Env) :
    value (sumForms ts) σ = (ts.map (fun f => value f σ)).sum := by
  induction ts with
  | nil => simp [sumForms]
  | cons f ts ih =>
    change value (Linear.add f (sumForms ts)) σ = _
    rw [value_add,ih,List.map_cons,List.sum_cons]

theorem Rel.listAll (hr : Rel R) (hx : Primrec xs) :
    Rel (fun z σ => ∀ b ∈ xs z, R (z,b) σ) := by
  obtain ⟨s,hs,eq⟩ := hr
  have h : Primrec (fun z => (xs z).map (fun b => s (z,b))) := Primrec.list_map hx hs
  refine ⟨_,every_pr.comp h,fun z σ => ?_⟩
  simp only [sat_every,List.forall_mem_map,eq]

theorem Rel.listAny (hr : Rel R) (hx : Primrec xs) :
    Rel (fun z σ => ∃ b ∈ xs z, R (z,b) σ) := by
  obtain ⟨s,hs,eq⟩ := hr
  have h : Primrec (fun z => (xs z).map (fun b => s (z,b))) := Primrec.list_map hx hs
  refine ⟨_,someOf_pr.comp h,fun z σ => ?_⟩
  rw [sat_someOf]
  constructor
  · rintro ⟨t,ht,ok⟩
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ht
    exact ⟨b,hb,(eq _ _).mp ok⟩
  · rintro ⟨b,hb,ok⟩
    exact ⟨_,List.mem_map.mpr ⟨b,hb,rfl⟩,(eq _ _).mpr ok⟩

theorem Expr.sum (he : Expr e) (hx : Primrec xs) :
    Expr (fun z σ => ((xs z).map (fun b => e (z,b) σ)).sum) := by
  obtain ⟨f,hf,eq⟩ := he
  have h : Primrec (fun z => (xs z).map (fun b => f (z,b))) := Primrec.list_map hx hf
  refine ⟨_,sumForms_pr.comp h,fun z σ => ?_⟩
  simp only [value_sumForms,List.map_map,Function.comp_def,eq]

end Arena.Presburger
