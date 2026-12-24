import Arena.FinitePresburgerCut

/-! Eliminating one integer, any finite block, or the full environment.
The latter requires no external bound on the number of variables. -/

namespace Arena.Presburger

def projectClause (i : Nat) (c : Clause) : Formula :=
  (candidates i c).map (attempt i c)

def project (i : Nat) (s : Formula) : Formula := s.flatMap (projectClause i)

def projectMany (is : List Nat) (s : Formula) : Formula := is.foldr project s

def variables (s : Formula) : List Nat :=
  s.flatMap fun c => c.flatMap fun l => l.2.2.2.map Prod.fst

def testAtom (m : Nat) (x : Int) : Bool :=
  if m = 0 then decide (0 ≤ x) else decide (residue x m = 0)

def testLit (l : Lit) (ρ : Env) : Bool := decide (l.2.1 = testAtom l.1 (value l.2.2 ρ))

def test (s : Formula) (ρ : Env) : Bool :=
  s.any fun c => c.all fun l => testLit l ρ

def evaluate (s : Formula) : Bool := test s fun _ => 0
def feasible (s : Formula) : Bool := evaluate (projectMany (variables s) s)

variable {s : Formula} {c : Clause} {l : Lit} {ρ σ : Env} {x : Int} {i m : Nat} {is : List Nat}

@[simp] theorem sat_projectClause :
    Sat (projectClause i c) ρ ↔ ∃ x, Valid c (put ρ i x) := by
  constructor
  · rintro ⟨d,hd,ok⟩
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hd
    obtain ⟨x,_,hx⟩ := (valid_attempt (candidate_pos hw)).mp ok
    exact ⟨x,hx⟩
  · rintro ⟨x,hx⟩
    obtain ⟨w,hw,eq⟩ := candidate_exists hx
    exact ⟨_,List.mem_map.mpr ⟨w,hw,rfl⟩,(valid_attempt (candidate_pos hw)).mpr eq⟩

@[simp] theorem sat_project :
    Sat (project i s) ρ ↔ ∃ x, Sat s (put ρ i x) := by
  constructor
  · rintro ⟨d,hd,ok⟩
    obtain ⟨c,hc,hd⟩ := List.mem_flatMap.mp hd
    obtain ⟨x,hx⟩ := sat_projectClause.mp ⟨d,hd,ok⟩
    exact ⟨x,c,hc,hx⟩
  · rintro ⟨x,c,hc,ok⟩
    obtain ⟨d,hd,v⟩ := sat_projectClause.mpr ⟨x,ok⟩
    exact ⟨d,List.mem_flatMap.mpr ⟨c,hc,hd⟩,v⟩

@[simp] theorem sat_projectMany :
    Sat (projectMany is s) ρ ↔ ∃ σ, Sat s (patch ρ is σ) := by
  induction is generalizing ρ with
  | nil =>
    have e (σ : Env) : patch ρ [] σ = ρ := by funext j; simp [patch]
    simp only [projectMany,List.foldr_nil,e]
    exact ⟨fun h => ⟨ρ,h⟩,fun ⟨_,h⟩ => h⟩
  | cons i is ih =>
    change Sat (project i (projectMany is s)) ρ ↔ _
    rw [sat_project]
    constructor
    · rintro ⟨x,h⟩
      obtain ⟨σ,hσ⟩ := ih.mp h
      refine ⟨patch (put ρ i x) is σ,?_⟩
      have e : patch ρ (i::is) (patch (put ρ i x) is σ) = patch (put ρ i x) is σ := by
        funext j
        by_cases hi : j = i <;> by_cases hj : j ∈ is <;> simp [patch,put,hi,hj]
      rwa [e]
    · rintro ⟨σ,h⟩
      refine ⟨σ i,ih.mpr ⟨σ,?_⟩⟩
      have e : patch (put ρ i (σ i)) is σ = patch ρ (i::is) σ := by
        funext j
        by_cases hi : j = i <;> by_cases hj : j ∈ is <;> simp [patch,put,hi,hj]
      rwa [e]

theorem value_congr {f : Form} (h : ∀ t ∈ f.2, ρ t.1 = σ t.1) : value f ρ = value f σ := by
  rcases f with ⟨b,ts⟩
  unfold value Linear.val
  congr 1
  change Linear.sumTerms ts ρ = Linear.sumTerms ts σ
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [Linear.sum_cons,Linear.sum_cons,h t (List.mem_cons_self ..),ih (fun _ hx => .trans
      (h _ (List.mem_cons_of_mem _ hx)) rfl)]

theorem sat_congr (h : ∀ i ∈ variables s, ρ i = σ i) : Sat s ρ ↔ Sat s σ := by
  have eq (c) (hc : c ∈ s) (l : Lit) (hl : l ∈ c) : Holds l ρ ↔ Holds l σ := by
    have e (t) (ht : t ∈ l.2.2.2) : ρ t.1 = σ t.1 :=
      h _ (List.mem_flatMap.mpr ⟨c,hc,List.mem_flatMap.mpr ⟨l,hl,List.mem_map.mpr ⟨t,ht,rfl⟩⟩⟩)
    unfold Holds
    rw [value_congr e]
  exact ⟨fun ⟨c,hc,ok⟩ => ⟨c,hc,fun l hl => (eq c hc l hl).mp (ok l hl)⟩,
    fun ⟨c,hc,ok⟩ => ⟨c,hc,fun l hl => (eq c hc l hl).mpr (ok l hl)⟩⟩

@[simp] theorem testAtom_iff : testAtom m x = true ↔ Atom m x := by
  by_cases hm : m = 0
  · simp [testAtom,hm]
  · have nn := Int.emod_nonneg x (show (m:Int) ≠ 0 by omega)
    rw [testAtom,ite_eq_right hm,decide_eq_true_eq,atom_mod (Nat.pos_of_ne_zero hm),
      Int.dvd_iff_emod_eq_zero,residue]
    omega

@[simp] theorem testLit_iff : testLit l ρ = true ↔ Holds l ρ := by
  rw [testLit,decide_eq_true_eq,Holds,← testAtom_iff]
  cases l.2.1 <;> cases testAtom l.1 (value l.2.2 ρ) <;> simp

@[simp] theorem test_iff : test s ρ = true ↔ Sat s ρ := by
  simp only [test,List.any_eq_true,List.all_eq_true,testLit_iff,Sat,Valid]

@[simp] theorem evaluate_iff : evaluate s = true ↔ Sat s (fun _ => 0) := test_iff

theorem feasible_iff : feasible s = true ↔ ∃ ρ, Sat s ρ := by
  rw [feasible,evaluate_iff,sat_projectMany]
  constructor
  · exact fun ⟨_,h⟩ => ⟨_,h⟩
  · rintro ⟨σ,h⟩
    exact ⟨σ,(sat_congr (fun i hi => ite_eq_left hi)).mpr h⟩

end Arena.Presburger
