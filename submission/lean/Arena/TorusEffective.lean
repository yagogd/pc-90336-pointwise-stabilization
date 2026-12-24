import Arena.Torus
import Arena.Effective

/-!
PC-90336. Primitive-recursive reduction of arbitrary nonnegative periodic
heights to stable heights, and equivalence of *uniform computable* decision
problems. This module does not postulate a solver for either problem.
-/

namespace Arena.Torus

theorem raw_pr {α : Type} [Primcodable α] {a : α → Input} {i j : α → Nat}
    (ha : Primrec a) (hi : Primrec i) (hj : Primrec j) :
    Primrec (fun z => raw (a z) (i z,j z)) := by
  have xi := Primrec.nat_mod.comp hi (width_pr.comp ha)
  have yj := Primrec.nat_mod.comp hj (height_pr.comp ha)
  have col := (Primrec.list_getD ([] : List Nat)).comp
    (Primrec.snd.comp (Primrec.snd.comp ha)) xi
  refine ((Primrec.list_getD 0).comp col yj).of_eq ?_
  intro z
  simp only [raw,residue,← Int.natCast_emod,Int.toNat_natCast]

private def fire (v : Nat) : Nat := if 4 ≤ v then 1 else 0

private theorem fire_pr : Primrec fire :=
  Primrec.ite (Primrec.nat_le.comp (Primrec.const 4) Primrec.id)
    (Primrec.const 1) (Primrec.const 0)

private theorem one (b : Field) (x : Site) : count b 1 x = fire (b x) := by
  simp [count,step,enabled,incoming,fire]

private theorem left (a : Input) (i j : Nat) :
    raw a (↑(i+a.1), (j:Int)) = raw a ((i:Int)-1, (j:Int)) := by
  have h := raw_axial a ((i:Int)-1, (j:Int)) 1 0
  simp only [width, Int.one_mul, Int.zero_mul, Int.add_zero] at h
  rw [show (↑(i+a.1):Int) = (i:Int)-1 + ↑(a.1+1) by omega]
  exact h

private theorem down (a : Input) (i j : Nat) :
    raw a ((i:Int), ↑(j+a.2.1)) = raw a ((i:Int),(j:Int)-1) := by
  have h := raw_axial a ((i:Int), (j:Int)-1) 0 1
  simp only [height, Int.one_mul, Int.zero_mul, Int.add_zero] at h
  rw [show (↑(j+a.2.1):Int) = (j:Int)-1 + ↑(a.2.1+1) by omega]
  exact h

private theorem next_pr {α : Type} [Primcodable α] {a : α → Input} {i j : α → Nat}
    (ha : Primrec a) (hi : Primrec i) (hj : Primrec j) :
    Primrec (fun z => state (raw (a z)) 1 (i z,j z)) := by
  have c := raw_pr ha hi hj
  have e := fire_pr.comp (raw_pr ha (Primrec.succ.comp hi) hj)
  have w := fire_pr.comp (raw_pr ha (Primrec.nat_add.comp hi (Primrec.fst.comp ha)) hj)
  have n := fire_pr.comp (raw_pr ha hi (Primrec.succ.comp hj))
  have s := fire_pr.comp
    (raw_pr ha hi (Primrec.nat_add.comp hj (Primrec.fst.comp (Primrec.snd.comp ha))))
  have got := Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp e w) n) s
  refine (Primrec.nat_sub.comp (Primrec.nat_add.comp c got)
    (Primrec.nat_mul.comp (Primrec.const 4) (fire_pr.comp c))).of_eq ?_
  intro z
  simp only [state,incoming,one,E,W,N,S,left,down,Int.natCast_succ]

private theorem range_map {α : Type} (n : Nat) (f : Nat → α) :
    (List.range n).map f = List.ofFn (fun k : Fin n => f k.val) := by
  apply List.ext_getElem <;> simp

private theorem sample_table_pr (b : Input → Field)
    (h : ∀ {α : Type} [Primcodable α] {a : α → Input} {i j : α → Nat},
      Primrec a → Primrec i → Primrec j → Primrec (fun z => b (a z) (i z,j z))) :
    Primrec (fun a : Input => sample (b a) a.1 a.2.1) := by
  have m : Primrec (fun a : Input => (List.range (width a)).map (fun i : Nat =>
      (List.range (height a)).map (fun j : Nat => b a (i,j)))) := by
    apply Primrec.list_map (Primrec.list_range.comp width_pr)
    unfold Primrec₂
    apply Primrec.list_map (Primrec.list_range.comp (height_pr.comp Primrec.fst))
    unfold Primrec₂
    exact h (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst) Primrec.snd
  refine (Primrec.fst.pair ((Primrec.fst.comp Primrec.snd).pair m)).of_eq ?_
  intro a
  simp only [sample,range_map,width,height]

theorem advance_pr : Primrec advance :=
  sample_table_pr (fun a => state (raw a) 1) next_pr

/-- Re-encode the stable interpretation as an unrestricted nonnegative input. -/
def normalized (a : Input) : Input := sample (background a) a.1 a.2.1

theorem normalized_pr : Primrec normalized :=
  sample_table_pr background sample_pr

theorem normalized_eq (a : Input) : raw (normalized a) = background a :=
  raw_sample (background_axial a)

theorem atRest_pr : Primrec atRest := by
  have h : Primrec (fun a : Input => (List.range (width a)).all (fun i : Nat =>
      (List.range (height a)).all (fun j : Nat => decide (raw a (i,j) ≤ 3)))) := by
    apply Primrec.list_all (Primrec.list_range.comp width_pr)
    unfold Primrec₂
    apply Primrec.list_all (Primrec.list_range.comp (height_pr.comp Primrec.fst))
    unfold Primrec₂
    exact (Primrec.nat_le.comp
      (raw_pr (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst) Primrec.snd)
      (Primrec.const 3)).decide
  refine h.of_eq ?_
  intro a
  apply Bool.eq_iff_iff.mpr
  simp [atRest,cells,List.all_eq_true]

private theorem pow4_pr : Primrec (fun n : Nat => 4 ^ n) := by
  have it : Primrec₂ (fun (_ : Nat) (k : Nat) => k * 4) :=
    Primrec.nat_mul.comp Primrec.snd (Primrec.const 4)
  refine (Primrec.nat_iterate Primrec.id (Primrec.const 1) it).of_eq ?_
  intro n
  change (fun k : Nat => k * 4)^[n] 1 = 4 ^ n
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, Nat.pow_succ]

theorem horizon_pr : Primrec (fun a : Input => horizon (width a) (height a)) := by
  refine (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp width_pr height_pr)
    (pow4_pr.comp (Primrec.nat_add.comp width_pr height_pr)))).of_eq ?_
  intro a
  rw [horizon_eq]

/-- Use exactly the proved horizon for the computability argument. The earlier
short-circuiting implementation and this one agree on the decoded fields. -/
def terminal (a : Input) : Input := advance^[horizon (width a) (height a)] a

theorem terminal_pr : Primrec terminal :=
  Primrec.nat_iterate (h := fun _ a => advance a) horizon_pr Primrec.id
    (advance_pr.comp Primrec.snd)

theorem advance_iterate (a : Input) (t : Nat) : raw (advance^[t] a) = state (raw a) t := by
  induction t with
  | zero => exact (state_zero _).symm
  | succ t ih => rw [Function.iterate_succ_apply', advance_correct, ih, ← state_add]

theorem terminal_eq (a : Input) :
    raw (terminal a) = state (raw a) (horizon (width a) (height a)) :=
  advance_iterate _ _

theorem terminal_ok (a : Input) : atRest (terminal a) = true ↔ ¬ Explodes (raw a) := by
  rw [atRest_iff, terminal_eq]
  exact horizon_correct (raw_axial a) (Nat.succ_pos _) (Nat.succ_pos _)

theorem terminal_decode {a : Input} (h : atRest (terminal a) = true) :
    background (terminal a) = state (raw a) (horizon (width a) (height a)) :=
  (decode_stable ((atRest_iff _).mp h)).trans (terminal_eq a)

theorem agrees {a r : Input} (h : reduce a = some r) :
    atRest (terminal a) = true ∧ background (terminal a) = background r := by
  have hs : atRest (terminal a) = true :=
    (terminal_ok a).mpr (fun he => by have := (reduce_none _).mpr he; rw [h] at this; contradiction)
  exact ⟨hs,(terminal_decode hs).trans (reduce_some h).2.symm⟩

abbrev Query := Input × List (Site × Nat)

/-- Positive output means pointwise stabilization of the given physical list. -/
def DecidesPC (decode : Input → Field) (d : Query → Bool) : Prop :=
  ∀ z, d z = true ↔ ¬ InfiniteAt (deposit (decode z.1) z.2) O

def PCProblem (decode : Input → Field) : Prop :=
  ∃ d : Query → Bool, Computable d ∧ DecidesPC decode d

theorem pc_terminal (a : Input) (xs : List (Site × Nat)) :
    (¬ InfiniteAt (deposit (raw a) xs) O) ↔
      atRest (terminal a) = true ∧ ¬ InfiniteAt (deposit (background (terminal a)) xs) O := by
  rw [pc_reduction]
  cases hr : reduce a with
  | none =>
    have hn : ¬ atRest (terminal a) = true :=
      fun h => (terminal_ok a).mp h ((reduce_none a).mp hr)
    simp [hn]
  | some r =>
    obtain ⟨h,hh⟩ := agrees hr
    simp [h,hh]

def liftPC (d : Query → Bool) (z : Query) : Bool :=
  bif atRest (terminal z.1) then d (terminal z.1,z.2) else false

theorem liftPC_computable {d : Query → Bool} (hd : Computable d) :
    Computable (liftPC d) :=
  Computable.cond ((atRest_pr.comp terminal_pr).to_comp.comp Computable.fst)
    (hd.comp ((terminal_pr.to_comp.comp Computable.fst).pair Computable.snd))
    (Computable.const false)

theorem liftPC_correct {d : Query → Bool} (hd : DecidesPC background d) :
    DecidesPC raw (liftPC d) := by
  intro z
  rw [pc_terminal]
  unfold liftPC
  cases h : atRest (terminal z.1) <;> simp [hd (terminal z.1,z.2)]

def restrictPC (d : Query → Bool) (z : Query) : Bool := d (normalized z.1,z.2)

theorem restrictPC_computable {d : Query → Bool} (hd : Computable d) :
    Computable (restrictPC d) :=
  hd.comp ((normalized_pr.to_comp.comp Computable.fst).pair Computable.snd)

theorem restrictPC_correct {d : Query → Bool} (hd : DecidesPC raw d) :
    DecidesPC background (restrictPC d) := by
  intro z
  simpa only [restrictPC, normalized_eq] using hd (normalized z.1,z.2)

/-- Equivalence, not an unconditional decision theorem. Both sides require
a single total Mathlib-computable function on the finite encoded data. -/
theorem pc_equiv : PCProblem raw ↔ PCProblem background := by
  constructor
  · rintro ⟨d,h,c⟩
    exact ⟨restrictPC d,restrictPC_computable h,restrictPC_correct c⟩
  · rintro ⟨d,h,c⟩
    exact ⟨liftPC d,liftPC_computable h,liftPC_correct c⟩

theorem pc_by_words :
    PCProblem raw ↔ ∃ d : Query → Bool, Computable d ∧
      ∀ a xs, d (a,xs) = true ↔ ¬ WordInfiniteAt (deposit (raw a) xs) O := by
  simp only [PCProblem, DecidesPC, wordInfiniteAt_iff, Prod.forall]

theorem pc_by_bound :
    PCProblem raw ↔ ∃ d : Query → Bool, Computable d ∧
      ∀ a xs, d (a,xs) = true ↔ ∃ B, ∀ x t, count (deposit (raw a) xs) t x ≤ B := by
  simp only [PCProblem, DecidesPC, Prod.forall, pc_uniform]

end Arena.Torus
