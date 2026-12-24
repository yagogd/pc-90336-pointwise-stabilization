import Arena.RunInnerTrial
import Arena.RunInnerFold

/-! Executable version of the polygon certificate's inner verifier. -/
namespace Arena.Runtime
open Arena.Finite Arena.Pinned Arena.Alt

def innerFitTest (p q : Nat) (V : List Site) (k : Nat) (t : ShapeCode)
    (N : Nat) (cs : List Trace.RayCode) (A : Nat) (ns : List Site)
    (P Q D W : Nat) (cl : SelectionCode) (w : Table) (e : PanelCode) (u : Table) : Bool :=
  if pos : 0 < p ∧ 0 < q then
    let hH : Height (shapeRead V k t) := Place.current.shapeRead V k t
    let bits := innerTrial pos.1 pos.2 cs A ns P Q D hH cl w
    @decide _ (innerFits (e:=readPanel p q e) hH bits (readPanel_height pos.1 pos.2 e)
      (innerWallBit ns W D N (readPanel p q e) u))
  else false

def innerCase (b : Field) (p q : Nat) (xs : Table) (a : Field)
    (V : List Site) (k : Nat) (t : ShapeCode) (N : Nat) (cs : List Trace.RayCode)
    (A : Nat) (ns : List Site) (P Q D W : Nat) (ms : List Site) (r B : Nat)
    (cl : SelectionCode) (w : Table) (code : RejectCode) : Bool :=
  innerWith b p q xs a V k t N cs A ns P Q D W ms r B cl w code
    (innerFitTest p q V k t N cs A ns P Q D W cl w)

/-- With no rays the trial mask does not inspect the trace table.
Run its sole representative once, even when the unused table would
have had a very large domain. -/
private def traceDomain (cs : List Trace.RayCode) (cells : Unit → List Site) : List Site :=
  match cs with
  | [] => []
  | _::_ => cells ()

def innerTest (b : Field) (p q : Nat) (xs : Table) (a : Field)
    (V : List Site) (k : Nat) (t : ShapeCode) (N : Nat) (cs : List Trace.RayCode)
    (A : Nat) (ns : List Site) (P Q D : Nat) (es : List PanelCode) (ms : List Site)
    (r B : Nat) (ws : List RejectCode) : Bool :=
  let W := wallPeriod P Q (es.map (readPanel p q))
  let rs := Trace.rays p q cs
  let M := Trace.period P Q rs
  innerStream es (fun _ => fortSquare (atlasBound ns W W D))
    (fun _ => traceDomain cs (fun _ => fortSquare
      (atlasBound (Trace.names ns rs) M M (Trace.depth D A))))
    (fun z => innerCase b p q xs a V k t N cs A ns P Q D W ms r B z.1 z.2) ws

variable {b a : Field} {p q k P Q D W N A r B : Nat}
    {xs w : Table} {ns V ms : List Site} {t : ShapeCode}
    {cs : List Trace.RayCode} {cl : SelectionCode} {code : RejectCode}
    {es : List PanelCode} {ws : List RejectCode}

theorem innerCase_eq (hp : 0 < p) (hq : 0 < q) :
    innerCase b p q xs a V k t N cs A ns P Q D W ms r B cl w code =
      Pinned.innerCase b p q xs a V k t N cs A ns P Q D W ms r B cl w code := by
  apply innerWith_eq
  intro e u
  simp only [innerFitTest,dite_eq_left (And.intro hp hq),decide_eq_true_eq]

private theorem constantTrace (es : List PanelCode) (wall : List Table) (ys : List Site)
    (test : SelectionCode × Table → RejectCode → Bool) (ws : List RejectCode)
    (same : ∀ l t i, test (l,t) i = test (l,[]) i) :
    coverTest (innerPairs es wall (tables 1 [])) test ws =
      coverTest (innerPairs es wall (tables 1 ys)) test ws := by
  apply Bool.eq_iff_iff.mpr
  simp only [coverTest_spec,innerPairs,List.forall_mem_flatMap,List.forall_mem_map]
  constructor
  · intro h l ml u _
    obtain ⟨i,m,e⟩ := h l ml [] (by simp [tables])
    exact ⟨i,m,(same l u i).trans e⟩
  · intro h l ml u _
    obtain ⟨i,m,e⟩ := h l ml _ (Trace.bit_tables (fun _ => 0) (fun _ => Nat.zero_le _) ys)
    exact ⟨i,m,(same l u i).trans ((same _ _ _).symm.trans e)⟩

private theorem case_no_rays :
    Pinned.innerCase b p q xs a V k t N [] A ns P Q D W ms r B cl w code =
      Pinned.innerCase b p q xs a V k t N [] A ns P Q D W ms r B cl [] code := by
  have same (u : Table) :
      trial p q [] A ns P Q D (shapeRead V k t) (readSelection p q cl) u =
        Trace.base (shapeRead V k t) (plainList (readSelection p q cl)) := by
    funext x
    simp [trial,Trace.mask,Trace.rays,Trace.lanes]
  apply Bool.eq_iff_iff.mpr
  simp only [Pinned.innerCase,Bool.or_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,same]

theorem innerTest_eq (hp : 0 < p) (hq : 0 < q) :
    innerTest b p q xs a V k t N cs A ns P Q D es ms r B ws =
      Pinned.innerTest b p q xs a V k t N cs A ns P Q D es ms r B ws := by
  simp only [innerTest,Pinned.innerTest,innerStream_eq,wallTables,Trace.maskTables]
  have cases_eq (W : Nat) :
      (fun z : SelectionCode × Table =>
        innerCase b p q xs a V k t N cs A ns P Q D W ms r B z.1 z.2) =
      (fun z : SelectionCode × Table =>
        Pinned.innerCase b p q xs a V k t N cs A ns P Q D W ms r B z.1 z.2) :=
    funext fun _ => funext fun _ => innerCase_eq hp hq
  rw [cases_eq]
  cases cs with
  | nil => exact constantTrace _ _ _ _ _ (fun _ _ _ => case_no_rays)
  | cons _ _ => rfl

#print axioms innerCase_eq
#print axioms innerTest_eq
end Arena.Runtime
