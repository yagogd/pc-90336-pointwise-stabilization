import Arena.FiniteBasisValid

/-! Equivalence of the decision problems on two finite encodings.
The input validator is included in the decision relation, so malformed
tables have the fixed answer false. -/

namespace Arena.Torus.Skew

open Arena.Finite

def axial (a : Input) : Data :=
  (((width a,0),(0,height a)),
    (residuesBox (width a) (height a)).map (fun x => (x,raw a x)))

theorem axial_presents (a : Input) : Presents (axial a) (raw a) := by
  have hp : 0 < width a := Nat.succ_pos _
  have hq : 0 < height a := Nat.succ_pos _
  constructor
  · have := Int.mul_pos (show (0:Int) < width a by omega) (show (0:Int) < height a by omega)
    simp only [axial,determinant,Int.zero_mul,Int.sub_zero]
    omega
  · intro x i j
    simpa [axial,move] using raw_axial a x i j
  · intro x
    let y := repOf (width a) (height a) x
    refine ⟨(y,raw a y),List.mem_map.mpr ⟨y,repOf_mem hp hq x,rfl⟩,
      x.1/(width a:Int),x.2/(height a:Int),?_⟩
    simp only [move,axial,y,repOf,Int.mul_zero,Int.add_zero,residue_expand _ hp,residue_expand _ hq]
  · intro r hr
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hr
    rfl

theorem raw_signed_pr : Primrec₂ raw := by
  unfold Primrec₂
  have xi : Primrec (fun z : Input × Site => residue z.2.1 (width z.1)) :=
    residue_pr.comp (Primrec.fst.comp Primrec.snd) (width_pr.comp Primrec.fst)
  have yj : Primrec (fun z : Input × Site => residue z.2.2 (height z.1)) :=
    residue_pr.comp (Primrec.snd.comp Primrec.snd) (height_pr.comp Primrec.fst)
  exact (Primrec.list_getD 0).comp
    ((Primrec.list_getD ([] : List Nat)).comp
      (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) xi) yj

theorem axial_pr : Primrec axial := by
  have axes := ((cast_pr.comp width_pr).pair (Primrec.const (0:Int))).pair
    ((Primrec.const (0:Int)).pair (cast_pr.comp height_pr))
  exact axes.pair (Primrec.list_map (residuesBox_pr.comp width_pr height_pr)
    (Primrec.snd.pair raw_signed_pr))

def Settles (z : Request) : Prop :=
  ∃ b, Presents z.1 b ∧ ∃ B, ∀ x w, Legal (deposit b z.2) w → visits w x ≤ B

def ExplosiveTable (u : Data) : Prop :=
  ∃ b, Presents u b ∧ Stable b ∧ ∃ m : Nat, 0 < m ∧ ∀ x : Site, ∀ k : Nat,
    ∃ w, Legal (add b O m) w ∧ k ≤ visits w x

theorem settles_iff (z : Request) :
    Settles z ↔ valid z.1 = true ∧ ¬ InfiniteAt (deposit (raw (query z).1) (query z).2) O := by
  constructor
  · rintro ⟨b,h,bound⟩
    refine ⟨(presents_iff.mp h).1,(pc_word_bound _ _).mpr ?_⟩
    simpa only [query,h.raw_eq] using bound
  · rintro ⟨yes,no⟩
    have h := valid_iff.mp yes
    refine ⟨_,h,?_⟩
    have bound := (pc_word_bound _ _).mp no
    simpa only [query,h.raw_eq] using bound

theorem explosiveTable_iff (u : Data) :
    ExplosiveTable u ↔ validStable u = true ∧ WordExplosive (background (rectify u)) := by
  constructor
  · rintro ⟨b,h,st,exp⟩
    refine ⟨validStable_iff.mpr (h.read_eq.symm ▸ And.intro h st),?_⟩
    rw [h.background_eq st]
    exact exp
  · rintro ⟨yes,exp⟩
    obtain ⟨h,st⟩ := validStable_iff.mp yes
    rw [h.background_eq st] at exp
    exact ⟨_,h,st,exp⟩

theorem pc_equiv :
    PCProblem raw ↔ ∃ d : Request → Bool, Computable d ∧ ∀ z, d z = true ↔ Settles z := by
  constructor
  · rintro ⟨d,hd,ok⟩
    refine ⟨fun z => valid z.1 && d (query z),Primrec.and.to_comp.comp
      (valid_pr.to_comp.comp Computable.fst) (hd.comp query_pr.to_comp),fun z => ?_⟩
    rw [Bool.and_eq_true,ok,settles_iff]
  · rintro ⟨d,hd,ok⟩
    refine ⟨fun z => d (axial z.1,z.2),hd.comp
      ((axial_pr.to_comp.comp Computable.fst).pair Computable.snd),fun z => ?_⟩
    have h := axial_presents z.1
    rw [ok,settles_iff]
    simp only [query,h.raw_eq,(presents_iff.mp h).1,true_and]

theorem levine_equiv :
    LevineProblem ↔ ∃ d : Data → Bool, Computable d ∧ ∀ u, d u = true ↔ ExplosiveTable u := by
  constructor
  · rintro ⟨d,hd,ok⟩
    refine ⟨fun u => validStable u && d (rectify u),Primrec.and.to_comp.comp
      validStable_pr.to_comp (hd.comp rectify_pr.to_comp),fun u => ?_⟩
    rw [Bool.and_eq_true,ok,explosiveTable_iff]
  · rintro ⟨d,hd,ok⟩
    refine ⟨fun a => d (axial (normalized a)),hd.comp (axial_pr.comp normalized_pr).to_comp,
      fun a => ?_⟩
    have h : Presents (axial (normalized a)) (background a) := by
      simpa only [normalized_eq] using axial_presents (normalized a)
    have yes : validStable (axial (normalized a)) = true := by
      apply validStable_iff.mpr
      rw [h.read_eq]
      exact ⟨h,background_stable a⟩
    rw [ok,explosiveTable_iff,yes,h.background_eq (background_stable a)]
    simp

#print axioms axial_pr
#print axioms pc_equiv
#print axioms levine_equiv

end Arena.Torus.Skew
