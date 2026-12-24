import Arena.AltTraceUniformPR

/-! Primitive-recursive verification of the full signature. The list
of panels is input, and only the two actual background periods are
required to be positive as hypotheses. -/
namespace Arena.Alt.Trace
open Arena.Point Arena.Slope Arena.Pinned Arena.Finite Arena.Presburger

variable {α : Type} [Primcodable α] {p q P Q D k N : α → Nat} {ns V : α → List Site}
  {e : α → Panel} {H : α → Signed} {t : α → ShapeCode} {es : α → List PanelCode}

theorem panel_uniform_pr (hn : Primrec ns) (hp : Primrec P) (hq : Primrec Q)
    (hd : Primrec D) (hh : Height H) (he : PanelPR e) (hf : Height (fun z => (e z).f)) :
    PrimrecPred (fun z => (e z).X ∈ ns z ∧ (e z).Y ∈ ns z ∧
      (e z).i.natAbs < D z ∧ (e z).j.natAbs < D z ∧
      Uniform (ns z) (P z) (Q z) (D z) (fun x => decide (H z x ≤ (e z).f x + (e z).m)) ∧
      Uniform (ns z) (P z) (Q z) (D z) (fun x => decide (H z x = (e z).f x + (e z).m))) := by
  have add := hf.add (Term.param he.m)
  have lo := uniform_bit_pr (A:=fun z x => H z x ≤ (e z).f x + (e z).m) hn hp hq hd (hh.le add)
  have eq := uniform_bit_pr (A:=fun z x => H z x = (e z).f x + (e z).m) hn hp hq hd (hh.eq add)
  exact (mem_pr.comp he.X hn).and ((mem_pr.comp he.Y hn).and
    ((Primrec.nat_lt.comp (abs_pr.comp he.i) hd).and
      ((Primrec.nat_lt.comp (abs_pr.comp he.j) hd).and (lo.and eq))))

theorem aligned_pr (hp : Primrec p) (hq : Primrec q)
    (pp : ∀ z, 0 < p z) (pq : ∀ z, 0 < q z) (hn : Primrec ns) (hv : Primrec V)
    (hP : Primrec P) (hQ : Primrec Q) (hD : Primrec D) (hk : Primrec k)
    (ht : Primrec t) (hN : Primrec N) (hs : Primrec es) :
    PrimrecPred (fun z => AlignedData (ns z) (V z) (P z) (Q z) (D z) (k z)
      (shapeRead (V z) (k z) (t z)) (N z) ((es z).map (readPanel (p z) (q z)))) := by
  have r : Primrec (fun z : α × PanelCode => z.1) := Primrec.fst
  have u := panel_uniform_pr (hn.comp r) (hP.comp r) (hQ.comp r) (hD.comp r)
    (H:=fun z => shapeRead (V z.1) (k z.1) (t z.1))
    ((Place.current.shapeRead hv hk ht).comp r)
    (readPanel_pr (hp.comp r) (hq.comp r) Primrec.snd)
    (readPanel_height (hp.comp r) (hq.comp r) (fun z => pp z.1) (fun z => pq z.1) Primrec.snd)
  have all := ((Rel.param u).listAll hs).primrec
  unfold AlignedData
  refine (Primrec.nat_lt.comp (Primrec.const 0) hP).and
    ((Primrec.nat_lt.comp (Primrec.const 0) hQ).and ((Primrec.nat_lt.comp hN hD).and
      ((shapeData_pr hn hv hP hQ hD hk ht).and ?_)))
  exact all.of_eq (by intro z; simp only [List.forall_mem_map])

theorem base_pr (hp : Primrec p) (hq : Primrec q) (hH : Primrec₂ H) (hs : Primrec es) :
    Primrec₂ (fun z => base (H z) ((es z).map (readPanel (p z) (q z)))) := by
  unfold Primrec₂ base
  simp only [List.any_map,Function.comp_def]
  apply Primrec.list_any (hs.comp Primrec.fst)
  have root : Primrec (fun z : (α × Site) × PanelCode => z.1.1) :=
    Primrec.fst.comp Primrec.fst
  have e := readPanel_pr (hp.comp root) (hq.comp root) Primrec.snd
  exact (Primrec.eq.comp (Primrec.comp hH Primrec.fst)
    (add_pr.comp (e.f.comp Primrec.id (Primrec.snd.comp Primrec.fst)) e.m)).decide

#print axioms base_pr
#print axioms aligned_pr
end Arena.Alt.Trace
