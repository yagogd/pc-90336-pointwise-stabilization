import Arena.FiniteBasis

/-! Primitive-recursive rectangularization and the two uniform
decision problems in the original two-vector presentation. -/

namespace Arena.Torus.Skew

open Arena.Finite Encodable

theorem gap_pr : Primrec₂ gap :=
  (sub_pr.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)).pair
    (sub_pr.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))

theorem same_pr {α : Type} [Primcodable α] {a c x y : α → Site} (ha : Primrec a)
    (hc : Primrec c) (hx : Primrec x) (hy : Primrec y) :
    Primrec (fun z => same (a z) (c z) (x z) (y z)) := by
  have h := gap_pr.comp hx hy
  have d := abs_pr.comp (det_pr.comp ha hc)
  have f := Primrec.nat_mod.comp (abs_pr.comp (det_pr.comp h hc)) d
  have g := Primrec.nat_mod.comp (abs_pr.comp (det_pr.comp ha h)) d
  exact ((Primrec.eq.comp f (Primrec.const 0)).and (Primrec.eq.comp g (Primrec.const 0))).decide

theorem read_pr : Primrec₂ read := by
  let f := fun (z : Data × Site) (r : (Site × Nat) × Nat) =>
    if same z.1.1.1 z.1.1.2 z.2 r.1.1 then r.1.2 else r.2
  have hf : Primrec₂ f := by
    have root : Primrec (fun z : (Data × Site) × (Site × Nat) × Nat => z.1.1.1) :=
      Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
    have test := same_pr (Primrec.fst.comp root) (Primrec.snd.comp root)
      (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
    exact Primrec.ite (Primrec.eq.comp test (Primrec.const true))
      (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr (Primrec.snd.comp Primrec.fst) (Primrec.const 0) hf

theorem side_pr : Primrec side :=
  Primrec.pred.comp (abs_pr.comp (det_pr.comp (Primrec.fst.comp Primrec.fst)
    (Primrec.snd.comp Primrec.fst)))

private theorem range_map {α : Type} (n : Nat) (f : Nat → α) :
    (List.range n).map f = List.ofFn (fun k : Fin n => f k.val) := by
  apply List.ext_getElem <;> simp

theorem rectify_pr : Primrec rectify := by
  have range := Primrec.list_range.comp (Primrec.succ.comp side_pr)
  have tab : Primrec (fun u : Data => (List.range (side u+1)).map fun i : Nat =>
      (List.range (side u+1)).map fun j : Nat => read u (i,j)) := by
    apply Primrec.list_map range
    unfold Primrec₂
    apply Primrec.list_map (range.comp Primrec.fst)
    unfold Primrec₂
    exact read_pr.comp (Primrec.fst.comp Primrec.fst)
      ((cast_pr.comp (Primrec.snd.comp Primrec.fst)).pair (cast_pr.comp Primrec.snd))
  exact (side_pr.pair (side_pr.pair tab)).of_eq (fun _ => by simp only [rectify,sample,range_map])

theorem query_pr : Primrec query :=
  (rectify_pr.comp Primrec.fst).pair Primrec.snd

theorem levine_primrec_of_solver {d : Input → Bool} (hd : Primrec d) (ok : DecidesLevine d) :
    ∃ r : Data → Bool, Primrec r ∧ ∀ u b, Presents u b → Stable b →
      (r u = true ↔ ∃ m : Nat, 0 < m ∧ ∀ x : Site, ∀ k : Nat,
        ∃ w, Legal (add b O m) w ∧ k ≤ visits w x) := by
  refine ⟨_,hd.comp rectify_pr,fun u b h st => ?_⟩
  have corr := ok (rectify u)
  rw [h.background_eq st] at corr
  exact corr

theorem pc_machine (pc : PCProblem raw) :
    ∃ c : Nat.Partrec.Code, ∀ z : Request,
      ∃ r : Bool, (∃ t, Nat.Partrec.Code.evaln t c (encode z) = some (encode r)) ∧
        (∀ t y, Nat.Partrec.Code.evaln t c (encode z) = some y → y = encode r) ∧
        ∀ b, Presents z.1 b →
          (r = true ↔ ∃ B, ∀ x w, Legal (deposit b z.2) w → visits w x ≤ B) ∧
          (r = false ↔ ∀ x : Site, ∀ k : Nat,
            ∃ w, Legal (deposit b z.2) w ∧ k ≤ visits w x) := by
  obtain ⟨d,hd,correct⟩ := pc
  obtain ⟨c,exec⟩ := bool_machine (hd.comp query_pr.to_comp)
  refine ⟨c,fun z => ⟨d (query z),(exec z).1,(exec z).2,fun b h => ?_⟩⟩
  have positive := (correct (query z)).trans (pc_word_bound _ _)
  have negative : d (query z) = false ↔ WordExplodes (deposit (raw (query z).1) (query z).2) := by
    rw [Bool.eq_false_iff,ne_eq,correct,not_not,wordExplodes_iff]
    exact ⟨propagates,fun h => h O⟩
  simp only [query,h.raw_eq] at positive negative
  exact ⟨positive,negative⟩

#print axioms rectify_pr
#print axioms levine_primrec_of_solver
#print axioms pc_machine

end Arena.Torus.Skew
