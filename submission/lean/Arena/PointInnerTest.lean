import Arena.PointInner
import Arena.FiniteCover

/-! A single finite pool of rejection certificates suffices. Instances
failing the trace or boundary check consume a dummy witness. -/
namespace Arena.Pinned

open Arena.Finite

def innerPairs (es : List PanelCode) (wall trace : List Table) : List (SelectionCode × Table) :=
  (catalog es ([] :: wall)).flatMap fun cl => trace.map fun w => (cl,w)

open scoped Classical in
noncomputable def innerCase (b : Field) (p q : Nat) (xs : Table) (a : Field)
    (V : List Site) (k : Nat) (t : ShapeCode) (N : Nat) (cs : List Alt.Trace.RayCode)
    (A : Nat) (ns : List Site) (P Q D W : Nat) (ms : List Site) (r B : Nat)
    (cl : SelectionCode) (w : Table) (code : RejectCode) : Bool :=
  let H := shapeRead V k t
  let rs := Alt.Trace.rays p q cs
  let l := readSelection p q cl
  let U := W * Alt.Trace.period P Q rs
  let bits := trial p q cs A ns P Q D H l w
  !(Alt.Trace.tryMatch b p q cs B ns V P Q D A H (Alt.Trace.base H (plainList l)) bits) ||
    !decide (∀ z ∈ walls l, Fits H bits z.1 (wallBit ns W D N z.1 z.2)) ||
    finalTest b p q xs a V k t (Alt.Trace.names ns rs) U U (Alt.Trace.depth D A)
      (totalBits ns W D N bits l) ms r code

noncomputable def innerTest (b : Field) (p q : Nat) (xs : Table) (a : Field)
    (V : List Site) (k : Nat) (t : ShapeCode) (N : Nat) (cs : List Alt.Trace.RayCode)
    (A : Nat) (ns : List Site) (P Q D : Nat) (es : List PanelCode) (ms : List Site)
    (r B : Nat) (ws : List RejectCode) : Bool :=
  let W := wallPeriod P Q (es.map (readPanel p q))
  coverTest (innerPairs es (wallTables ns W D)
      (Alt.Trace.maskTables ns P Q D A (Alt.Trace.rays p q cs)))
    (fun z => innerCase b p q xs a V k t N cs A ns P Q D W ms r B z.1 z.2) ws

private theorem pool_iff (u : Bool) (fit : Prop) [Decidable fit] (f : RejectCode → Bool) :
    (u = true → fit → ∃ code, f code = true) ↔
      ∃ code, (!u || !decide fit || f code) = true := by
  constructor
  · intro h
    by_cases test : u = true ∧ fit
    · obtain ⟨code,ok⟩ := h test.1 test.2
      exact ⟨code,by simp [ok]⟩
    refine ⟨default,?_⟩
    by_cases hu : u = true
    · simp [hu,show ¬ fit from fun hf => test ⟨hu,hf⟩]
    simp [Bool.eq_false_iff.mpr hu]
  · rintro ⟨code,h⟩ hu hf
    exact ⟨code,by simpa only [hu,decide_eq_true hf,Bool.not_true,Bool.false_or] using h⟩

theorem innerTest_iff {b a : Field} {p q k P Q D N A r B : Nat}
    {xs : Table} {V ns ms : List Site} {t : ShapeCode} {es : List PanelCode}
    {cs : List Alt.Trace.RayCode} :
    Inner b p q xs a V k t N cs A ns P Q D (es.map (readPanel p q)) ms r B ↔
      ∃ ws, innerTest b p q xs a V k t N cs A ns P Q D es ms r B ws = true := by
  classical
  simp only [Inner,options,catalog_map,List.forall_mem_map,innerTest,← coverTest_iff,
    innerPairs,List.forall_mem_flatMap,innerCase]
  exact forall_congr' fun cl => imp_congr_right fun _ =>
    forall_congr' fun w => imp_congr_right fun _ => pool_iff _ _ _

#print axioms innerTest_iff
end Arena.Pinned
