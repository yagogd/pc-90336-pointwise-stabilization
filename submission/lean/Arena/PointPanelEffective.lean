import Arena.PointPanel
import Arena.FinitePanel
import Arena.FiniteAtlasEffective

/-! Primitive-recursive generation and exterior tests for one tangent
panel. The test on the boundary uses the Presburger compiler at each
of the four neighbours. -/
namespace Arena.Pinned

open Arena.Finite Arena.Presburger

variable {α : Type} [Primcodable α] {ns : α → List Site} {W D N : α → Nat}
  {e : α → Panel} {t : α → Table} {C bits : α → Region} {H : α → Signed}

theorem wallTables_pr (hn : Primrec ns) (hw : Primrec W) (hd : Primrec D) :
    Primrec (fun z => wallTables (ns z) (W z) (D z)) :=
  tables_pr.comp (Primrec.const 1) (fortSquare_pr.comp (atlasBound_pr hn hw hw hd))

theorem wallBit_pr (hn : Primrec ns) (hw : Primrec W) (hd : Primrec D) (hN : Primrec N)
    (he : PanelPR e) (ht : Primrec t) :
    Primrec₂ (fun z => wallBit (ns z) (W z) (D z) (N z) (e z) (t z)) := by
  have axis {X : α → Site} (hx : Primrec X) :
      Primrec₂ (fun z x => decide ((N z:Int) ≤ projection (X z) x)) :=
    (le_pr.comp (cast_pr.comp (hN.comp Primrec.fst))
      (projection_pr.comp (hx.comp Primrec.fst) Primrec.snd)).decide
  exact Primrec.or.comp (Primrec.and.comp (axis he.X) (axis he.Y))
    (Primrec.nat_lt.comp (Primrec.const 0) (atlasRead_pr hn hw hw hd ht)).decide

theorem wallBit_zone (hn : Primrec ns) (hw : Primrec W) (hd : Primrec D) (hN : Primrec N)
    (he : PanelPR e) (ht : Primrec t) (pw : ∀ z, 0 < W z) :
    Zone (fun z x => wallBit (ns z) (W z) (D z) (N z) (e z) (t z) x = true) := by
  have x := Place.current (α:=α)
  have f := x.field hn hw hw hd pw pw (atlasRead_pr hn hw hw hd ht)
    (fun z => uniform_read (ns z) (W z) (W z) (D z) (t z))
  refine ((x.cone he.X he.Y hN).or ((Term.const 0).lt f)).congr ?_
  intro z ρ
  dsimp only
  rw [wallBit_iff]
  exact or_congr Iff.rfl (by omega)

theorem marked_height (hH : Height H)
    (hb : Zone (fun z x => bits z x = true)) :
    Height (fun z => Alt.Trace.marked (H z) (bits z)) := by
  refine (hH.add (Term.ite hb (Term.const 1) (Term.const 0))).congr ?_
  intro z ρ
  simp only [Alt.Trace.marked]
  by_cases b : bits z (ρ 0,ρ 1) = true
  · simp [b]
  · simp [Bool.eq_false_iff.mpr b]

theorem fits_pr (hH : Height H) (hbits : Zone (fun z x => bits z x = true))
    (he : PanelPR e) (hf : Height (fun z => (e z).f))
    (hC : Zone (fun z x => C z x = true)) :
    PrimrecPred (fun z => Fits (H z) (bits z) (e z) (C z)) := by
  have x := Place.current (α:=α)
  have top := marked_height hH hbits
  have edge {w : α → Env → Site} (hw : Place w) :
      Rel (fun z ρ => C z (w z ρ) ≠ true → (e z).f (w z ρ) + ((e z).m+1) ≤
        Alt.Trace.marked (H z) (bits z) (w z ρ)) :=
    (hw.test hC).not.imp (((hw.eval hf).add ((Term.param he.m).add (Term.const 1))).le
      (hw.eval top))
  unfold Fits Alt.Trace.Exterior
  apply exteriorSites
  refine hC.imp (((Term.param he.i).lt (x.projection he.X)).and
    (((Term.param he.j).lt (x.projection he.Y)).and
    ((hH.eq (hf.add (Term.param he.m))).and ?_)))
  exact x.allAdj (P:=fun z _ w => C z w ≠ true → (e z).f w + ((e z).m+1) ≤
    Alt.Trace.marked (H z) (bits z) w)
    (edge x.E) (edge x.W) (edge x.N) (edge x.S)

#print axioms fits_pr
#print axioms wallBit_pr
#print axioms wallBit_zone
#print axioms wallTables_pr

end Arena.Pinned
