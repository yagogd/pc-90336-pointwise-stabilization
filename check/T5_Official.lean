import Lean
import Arena.Answers

/-!
AUDIT FILE 5.  The problem text, rendered afresh (own input type, own round, own
count, own explicit encoding, machine-level "one algorithm that halts on every
input"), and

  official_iff : Official.Decided ↔ Arena.Questions.PC90336      (statement equivalence)
  official     : Official.Decided                                 (from pc90336)

The proof of `official_iff` does not use the decision theorem; this is checked in T5b.
-/
set_option autoImplicit false
namespace Official

abbrev Site := Int × Int

/-- "positive integers P,Q, a P×Q table of nonnegative integers ..., and a finite
list of sites with nonnegative integer additions." -/
structure Input where
  P : Nat
  Q : Nat
  P_pos : 0 < P
  Q_pos : 0 < Q
  table : Fin P → Fin Q → Nat
  adds : List (Site × Nat)

theorem res_lt (x : Int) {p : Nat} (hp : 0 < p) : (x % (p:Int)).toNat < p := by
  have h1 := Int.emod_lt_of_pos x (show (0:Int) < p by omega)
  have h2 := Int.emod_nonneg x (show (p:Int) ≠ 0 by omega)
  omega

/-- "defining b(x,y) by repetition on ℤ²" -/
def Input.b (I : Input) (z : Site) : Nat :=
  I.table ⟨_,res_lt z.1 I.P_pos⟩ ⟨_,res_lt z.2 I.Q_pos⟩

/-- "additions σ, extended by zero elsewhere" -/
def Input.σ (I : Input) (z : Site) : Nat := ((I.adds.filter fun p => p.1 = z).map Prod.snd).sum

/-- "Start with H = b + σ." -/
def Input.H (I : Input) (z : Site) : Nat := I.b z + I.σ z

/-- "its four axial neighbours" -/
def nbrs (z : Site) : List Site := [(z.1+1,z.2),(z.1-1,z.2),(z.1,z.2+1),(z.1,z.2-1)]

/-- "In each parallel round every site with at least four grains sends one grain to
each of its four axial neighbours, once in that round. There is no sink or boundary." -/
def round (h : Site → Nat) (z : Site) : Nat :=
  (if 4 ≤ h z then h z - 4 else h z) + ((nbrs z).filter fun w => 4 ≤ h w).length

def pile (h : Site → Nat) : Nat → Site → Nat
  | 0 => h
  | t+1 => round (pile h t)

/-- Number of firings at z during the first t rounds. -/
def firings (h : Site → Nat) (z : Site) : Nat → Nat
  | 0 => 0
  | t+1 => firings h z t + if 4 ≤ pile h t z then 1 else 0

/-- "the limiting number of firings at z" is the natural number n; u(z) < ∞ iff some n exists. -/
def Limit (h : Site → Nat) (z : Site) (n : Nat) : Prop := ∃ T, ∀ t, T ≤ t → firings h z t = n
def Fin' (h : Site → Nat) (z : Site) : Prop := ∃ n, Limit h z n

/-- The finite data as one natural number, spelled out. -/
def encInt : Int → Nat
  | .ofNat n => 2*n
  | .negSucc n => 2*n+1
def encList {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | a :: l => Nat.pair (f a) (encList f l) + 1
def Input.rows (I : Input) : List (List Nat) := List.ofFn fun i => List.ofFn fun j => I.table i j
def Input.code (I : Input) : Nat :=
  Nat.pair (Nat.pair I.P (Nat.pair I.Q (encList (encList id) I.rows)))
    (encList (fun p : Site × Nat => Nat.pair (Nat.pair (encInt p.1.1) (encInt p.1.2)) p.2) I.adds)

/-- "Does there exist one algorithm that halts on every input and decides whether u(0) < ∞?"
One program c, fixed before the input; on every input it halts, with output 1 if u(0) < ∞
and output 0 otherwise. -/
def Decided : Prop := ∃ c : Nat.Partrec.Code, ∀ I : Input,
  (c.eval I.code).Dom ∧ (1 ∈ c.eval I.code ↔ Fin' I.H (0,0)) ∧ (0 ∈ c.eval I.code ↔ ¬ Fin' I.H (0,0))

/-! ### Comparison with Arena/Questions.lean -/
open Arena.Questions

theorem count_nbrs (h : Site → Nat) (z : Site) :
    ((nbrs z).filter fun w => 4 ≤ h w).length =
      fires h (z.1+1,z.2) + fires h (z.1-1,z.2) + fires h (z.1,z.2+1) + fires h (z.1,z.2-1) := by
  simp only [nbrs,List.filter_cons,List.filter_nil,fires]
  by_cases a : 4 ≤ h (z.1+1,z.2) <;> by_cases b : 4 ≤ h (z.1-1,z.2) <;>
    by_cases c : 4 ≤ h (z.1,z.2+1) <;> by_cases d : 4 ≤ h (z.1,z.2-1) <;> simp [a,b,c,d]

theorem round_eq (h : Site → Nat) (z : Site) : round h z = after h z := by
  unfold round after
  rw [count_nbrs]
  have : (if 4 ≤ h z then h z - 4 else h z) = h z - 4 * fires h z := by
    unfold fires; split <;> omega
  omega

theorem same_dynamics (h : Site → Nat) (t : Nat) :
    (rounds h t).1 = pile h t ∧ ∀ z, (rounds h t).2 z = firings h z t := by
  induction t with
  | zero => exact ⟨rfl,fun _ => rfl⟩
  | succ t ih =>
    refine ⟨funext fun z => ?_,fun z => ?_⟩
    · show after (rounds h t).1 z = round (pile h t) z
      rw [ih.1,round_eq]
    · show (rounds h t).2 z + fires (rounds h t).1 z = _
      rw [ih.1,ih.2]
      rfl

theorem firings_mono (h : Site → Nat) (z : Site) {s t : Nat} (le : s ≤ t) : firings h z s ≤ firings h z t := by
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_add_right _ _)

theorem fin_iff (h : Site → Nat) (z : Site) : Fin' h z ↔ finiteAt h z := by
  constructor
  · rintro ⟨n,T,hT⟩
    refine ⟨n,fun t => ?_⟩
    rw [(same_dynamics h t).2,← hT _ (Nat.le_max_right t T)]
    exact firings_mono h z (Nat.le_max_left t T)
  · rintro ⟨B,hB⟩
    have hB' : ∀ t, firings h z t ≤ B := fun t => (same_dynamics h t).2 z ▸ hB t
    clear hB
    induction B with
    | zero => exact ⟨0,0,fun t _ => Nat.le_zero.mp (hB' t)⟩
    | succ B ih =>
      by_cases e : ∃ T, firings h z T = B+1
      · obtain ⟨T,hT⟩ := e
        exact ⟨B+1,T,fun t ht => Nat.le_antisymm (hB' t) (hT ▸ firings_mono h z ht)⟩
      · refine ih (fun t => ?_)
        have a := hB' t
        have b : firings h z t ≠ B+1 := fun q => e ⟨t,q⟩
        omega

def Input.request (I : Input) : Request := ((I.P,I.Q,I.rows),I.adds)

theorem sigma_eq (L : List (Site × Nat)) (x : Site) :
    (L.map fun p => if x = p.1 then p.2 else 0).sum = ((L.filter fun p => p.1 = x).map Prod.snd).sum := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    by_cases e : p.1 = x
    · simp [e,← ih]
    · simp [e,Ne.symm e,← ih]

theorem initial_eq (I : Input) : initial I.request = I.H := by
  funext x
  have hi := res_lt x.1 I.P_pos
  have hj := res_lt x.2 I.Q_pos
  simp only [initial,Input.request,Input.rows,tiled,Input.H,Input.b,Input.σ,sigma_eq,
    List.getD_eq_getElem?_getD,List.getElem?_ofFn,hi,hj,↓reduceDIte,Option.getD_some]

/-- The explicit code above is the encoding used inside `Computable` in the statement. -/
theorem code_eq (I : Input) : I.code = Encodable.encode I.request := by
  have int (n : Int) : encInt n = Encodable.encode n := by cases n <;> rfl
  have lst {α : Type} [Encodable α] (f : α → Nat) (hf : ∀ a, f a = Encodable.encode a) (l : List α) :
      encList f l = Encodable.encode l := by
    induction l with
    | nil => rfl
    | cons a l ih => simp only [encList,hf,ih,Encodable.encode_list_cons]
  simp only [Input.code,Input.request,Encodable.encode_prod_val]
  rw [lst (encList id) (lst id (fun _ => rfl)) I.rows,
    lst (fun p : Site × Nat => Nat.pair (Nat.pair (encInt p.1.1) (encInt p.1.2)) p.2)
      (fun p => by simp only [int]; rfl) I.adds]
  rfl

theorem of_PC90336 (h : PC90336) : Decided := by
  obtain ⟨d,hd,ok⟩ := h
  unfold Computable Partrec at hd
  obtain ⟨c,hc⟩ := Nat.Partrec.Code.exists_code.mp hd
  refine ⟨c,fun I => ?_⟩
  have val : c.eval I.code = Part.some (Encodable.encode (d I.request)) := by
    rw [hc,code_eq]; simp only [Encodable.encodek]; simp
  have cor := (ok I.request I.P_pos I.Q_pos).1
  rw [initial_eq,← fin_iff] at cor
  rw [val]
  refine ⟨trivial,?_,?_⟩
  · rw [← cor]; cases d I.request <;> simp
  · rw [← cor]; cases d I.request <;> simp

/-! Converse: from any machine for the official encoding to `PC90336`. -/

/-- Every request, even a malformed one, read as an official input. -/
def ofRequest (z : Request) : Input where
  P := z.1.1 - 1 + 1
  Q := z.1.2.1 - 1 + 1
  P_pos := Nat.succ_pos _
  Q_pos := Nat.succ_pos _
  table i j := (z.1.2.2.getD i.val []).getD j.val 0
  adds := z.2

def norm (z : Request) : Request :=
  ((z.1.1 - 1 + 1,z.1.2.1 - 1 + 1,(List.range (z.1.1 - 1 + 1)).map fun i =>
    (List.range (z.1.2.1 - 1 + 1)).map fun j => (z.1.2.2.getD i []).getD j 0),z.2)

theorem range_map {α : Type} (n : Nat) (f : Nat → α) :
    List.ofFn (fun k : _root_.Fin n => f k.val) = (List.range n).map f := by
  apply List.ext_getElem <;> simp

theorem norm_eq (z : Request) : (ofRequest z).request = norm z := by
  have row (i : Nat) : (List.ofFn fun j : _root_.Fin (z.1.2.1 - 1 + 1) => (z.1.2.2.getD i []).getD j.val 0) =
      (List.range (z.1.2.1 - 1 + 1)).map fun j => (z.1.2.2.getD i []).getD j 0 :=
    range_map _ (fun j => (z.1.2.2.getD i []).getD j 0)
  have rows : (ofRequest z).rows = (List.range (z.1.1 - 1 + 1)).map fun i =>
      (List.range (z.1.2.1 - 1 + 1)).map fun j => (z.1.2.2.getD i []).getD j 0 := by
    rw [← range_map (z.1.1 - 1 + 1) (fun i =>
      (List.range (z.1.2.1 - 1 + 1)).map fun j => (z.1.2.2.getD i []).getD j 0)]
    exact congrArg List.ofFn (funext fun i => row i.val)
  unfold Input.request
  rw [rows]
  rfl

theorem norm_pr : Primrec norm := by
  have one : Primrec (fun _ : Request => 1) := Primrec.const 1
  have p : Primrec (fun z : Request => z.1.1 - 1 + 1) :=
    Primrec.succ.comp (Primrec.nat_sub.comp (Primrec.fst.comp Primrec.fst) one)
  have q : Primrec (fun z : Request => z.1.2.1 - 1 + 1) :=
    Primrec.succ.comp (Primrec.nat_sub.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) one)
  have m : Primrec (fun z : Request => (List.range (z.1.1 - 1 + 1)).map fun i =>
      (List.range (z.1.2.1 - 1 + 1)).map fun j => (z.1.2.2.getD i []).getD j 0) := by
    apply Primrec.list_map (Primrec.list_range.comp p)
    unfold Primrec₂
    apply Primrec.list_map (Primrec.list_range.comp (q.comp Primrec.fst))
    unfold Primrec₂
    have cols : Primrec (fun w : (Request × Nat) × Nat => w.1.1.1.2.2) :=
      Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
    exact (Primrec.list_getD 0).comp ((Primrec.list_getD ([] : List Nat)).comp cols
      (Primrec.snd.comp Primrec.fst)) Primrec.snd
  exact (p.pair (q.pair m)).pair Primrec.snd

theorem ofRequest_H (z : Request) (hP : 0 < z.1.1) (hQ : 0 < z.1.2.1) : (ofRequest z).H = initial z := by
  funext x
  have e1 : z.1.1 - 1 + 1 = z.1.1 := by omega
  have e2 : z.1.2.1 - 1 + 1 = z.1.2.1 := by omega
  simp only [Input.H,Input.b,Input.σ,ofRequest,initial,tiled,sigma_eq,e1,e2]

/-- The two extra clauses of `PC90336` follow from the dichotomy, not from the decision. -/
theorem extra_clauses (z : Request) (hP : 0 < z.1.1) (hQ : 0 < z.1.2.1) :
    (finiteAt (initial z) (0,0) ↔ ∃ B : Nat, ∀ x t, (rounds (initial z) t).2 x ≤ B) ∧
    (¬ finiteAt (initial z) (0,0) ↔ ∀ x, infiniteAt (initial z) x) := by
  rw [← start_eq z hP hQ]
  simp only [finite_iff,rounds_eq,infinite_iff,not_not]
  exact ⟨Arena.Torus.pc_uniform _ _,⟨Arena.propagates,fun h => h (0,0)⟩⟩

theorem to_PC90336 (h : Decided) : PC90336 := by
  obtain ⟨c,hc⟩ := h
  have dom (z : Request) : (c.eval (Encodable.encode (norm z))).Dom := by
    rw [← norm_eq,← code_eq]; exact (hc _).1
  let v : Request → Nat := fun z => (c.eval (Encodable.encode (norm z))).get (dom z)
  have par : Partrec (fun z : Request => c.eval (Encodable.encode (norm z))) :=
    Nat.Partrec.Code.eval_part.comp (Computable.const c) (Primrec.encode.comp norm_pr).to_comp
  have comp : Computable v := par.of_eq_tot (fun z => Part.get_mem (dom z))
  have bit : Primrec (fun n : Nat => decide (n = 1)) :=
    (Primrec.eq.comp Primrec.id (Primrec.const 1)).decide
  refine ⟨fun z => decide (v z = 1),bit.to_comp.comp comp,fun z hP hQ => ?_⟩
  have key : decide (v z = 1) = true ↔ finiteAt (initial z) (0,0) := by
    rw [decide_eq_true_eq,← ofRequest_H z hP hQ,← fin_iff,← (hc (ofRequest z)).2.1,code_eq,norm_eq]
    constructor
    · intro e; rw [← e]; exact Part.get_mem (dom z)
    · intro m; exact Part.get_eq_of_mem m (dom z)
  have ex := extra_clauses z hP hQ
  refine ⟨key,key.trans ex.1,?_⟩
  rw [Bool.eq_false_iff,ne_eq,key]
  exact ex.2

/-- STATEMENT EQUIVALENCE. -/
theorem official_iff : Decided ↔ PC90336 := ⟨to_PC90336,of_PC90336⟩

/-- PC-90336, affirmative, in the wording above. -/
theorem official : Decided := official_iff.mpr pc90336

/-- The same in the usual recursion-theoretic form: the yes-instances form a recursive set
of codes.  (Mathlib's `ComputablePred` says this; its module is not part of the pinned download.) -/
theorem recursive_set : ∃ d : Request → Bool, Computable d ∧ ∀ z,
    (d z = true ↔ 0 < z.1.1 ∧ 0 < z.1.2.1 ∧ finiteAt (initial z) (0,0)) := by
  have g : Primrec (fun z : Request => decide (0 < z.1.1) && decide (0 < z.1.2.1)) :=
    Primrec.and.comp (Primrec.nat_lt.comp (Primrec.const 0) (Primrec.fst.comp Primrec.fst)).decide
      (Primrec.nat_lt.comp (Primrec.const 0) (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))).decide
  refine ⟨_,Primrec.and.to_comp.comp g.to_comp decidePC_comp,fun z => ?_⟩
  by_cases hP : 0 < z.1.1
  · by_cases hQ : 0 < z.1.2.1
    · have := (pc_correct z hP hQ).1
      simp [hP,hQ,this]
    · simp [hQ]
  · simp [hP]

/-- "Equivalently, take the supremum over finite legal sequences of individual firings":
the development's own word semantics, glued to `rounds` of Questions.lean in one line. -/
theorem development_legal_sequences (h : Site → Nat) (x : Site) (k : Nat) :
    (∃ w, Arena.Legal h w ∧ k ≤ Arena.visits w x) ↔ ∃ t, k ≤ (rounds h t).2 x := by
  simp only [rounds_eq]; exact Arena.word_threshold_iff_count h x k

/-- The first clause of `PC90336` alone is already equivalent to all three clauses. -/
theorem first_clause_suffices :
    PC90336 ↔ ∃ d : Request → Bool, Computable d ∧ ∀ z, 0 < z.1.1 → 0 < z.1.2.1 →
      (d z = true ↔ finiteAt (initial z) (0,0)) := by
  constructor
  · rintro ⟨d,hd,ok⟩
    exact ⟨d,hd,fun z hP hQ => (ok z hP hQ).1⟩
  · rintro ⟨d,hd,ok⟩
    refine ⟨d,hd,fun z hP hQ => ?_⟩
    have ex := extra_clauses z hP hQ
    refine ⟨ok z hP hQ,(ok z hP hQ).trans ex.1,?_⟩
    rw [Bool.eq_false_iff,ne_eq,ok z hP hQ]
    exact ex.2

#print axioms development_legal_sequences
#print axioms first_clause_suffices
#print axioms official_iff
#print axioms official
#print axioms recursive_set

/-! T5b. `official_iff` does not depend on the decision theorem. -/
open Lean in
run_meta do
  let env ← getEnv
  let usedBy (ci : ConstantInfo) : Array Name :=
    ci.type.getUsedConstants ++ match ci with
      | .defnInfo i => i.value.getUsedConstants
      | .thmInfo i => i.value.getUsedConstants
      | .opaqueInfo i => i.value.getUsedConstants
      | _ => #[]
  let walk (root : Name) : NameSet := Id.run do
    let mut seen : NameSet := {}
    let mut todo := #[root]
    while !todo.isEmpty do
      let n := todo.back!
      todo := todo.pop
      if seen.contains n then continue
      seen := seen.insert n
      if let some ci := env.find? n then
        for m in usedBy ci do
          unless seen.contains m do todo := todo.push m
    return seen
  for root in [``official_iff,``extra_clauses,``first_clause_suffices,``development_legal_sequences,``official] do
    let s := walk root
    let hits := #[``Arena.Questions.pc90336,``Arena.Questions.decidePC,``Arena.Questions.pc_correct,
      ``Arena.lupercio,``Arena.levine,``Arena.Runtime.pc].filter s.contains
    let mods := s.toArray.filterMap (fun n => env.getModuleIdxFor? n |>.map
      (fun i => toString env.header.moduleNames[i.toNat]!)) |>.filter (·.startsWith "Arena")
    let mods := mods.foldl (fun (acc : Array String) m => if acc.contains m then acc else acc.push m) #[]
    IO.println s!"{root}: {s.toArray.size} constants; decision results used: {hits}; Arena modules: {mods.size}"
    if mods.size ≤ 12 then IO.println s!"   {mods.qsort (· < ·)}"

end Official
