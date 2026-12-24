import Arena.Effective
import Arena.Axes

/-! A finite list of generating sets for convex candidates. Every generating
set has an implicit extra vertex 0. No claim is made here that the true
support body has the necessary radius or integrality. -/
namespace Arena.Bank

abbrev Point := Nat × Nat
abbrev Candidate := List Point
def size (a : Input) := width a * height a
def q0 (a : Input) := 300 * ((size a * size a) * (size a * size a))
def bound (a : Input) :=
  12 * (size a * size a) * q0 a * (8*q0 a + 3*size a + 1)
def dx (a : Input) := width a * bound a
def dy (a : Input) := height a * bound a
def grid (a : Input) : List Point :=
  (List.range (2*dx a + 1)).flatMap fun i =>
    (List.range (2*dy a + 1)).map fun j => (i,j)
def numerator (a : Input) (c : Point) : Site :=
  ((c.1:Int) - dx a,(c.2:Int) - dy a)
def inGrid (a : Input) (z : Site) : Prop :=
  z.1.natAbs ≤ dx a ∧ z.2.natAbs ≤ dy a

theorem grid_exact (a : Input) (z : Site) :
    inGrid a z ↔ ∃ c ∈ grid a, numerator a c = z := by
  simp only [inGrid,grid,List.mem_flatMap,List.mem_range,List.mem_map]
  constructor
  · intro h
    let i := (z.1+dx a).toNat
    let j := (z.2+dy a).toNat
    refine ⟨(i,j),⟨i,?_,j,?_,rfl⟩,?_⟩
    · unfold i; omega
    · unfold j; omega
    · apply Prod.ext <;> simp only [numerator,i,j] <;> omega
  · rintro ⟨c,⟨i,hi,j,hj,rfl⟩,rfl⟩
    simp only [numerator]
    omega

def subsets (xs : List Point) : List Candidate :=
  xs.foldr (fun i acc => acc ++ acc.map (fun ts => i::ts)) [[]]
def bank (a : Input) := subsets (grid a)

theorem subsets_exact (xs : List Point) (f : Point → Bool) :
    xs.filter f ∈ subsets xs := by
  induction xs with
  | nil => simp [subsets]
  | cons x xs ih =>
    change (x::xs).filter f ∈ subsets xs ++ (subsets xs).map (fun ts => x::ts)
    rw [List.mem_append]
    cases h : f x with
    | false => exact Or.inl (by simpa [List.filter_cons,h])
    | true => exact Or.inr (by simpa [List.filter_cons,h])

theorem all_choices_valid {xs : List Point} {c : Candidate} (h : c ∈ subsets xs) :
    ∀ x ∈ c, x ∈ xs := by
  induction xs generalizing c with
  | nil =>
    simp [subsets] at h
    simp [h]
  | cons a xs ih =>
    change c ∈ subsets xs ++ (subsets xs).map (fun ts => a::ts) at h
    rcases List.mem_append.mp h with e|e
    · exact fun x hx => .tail _ (ih e _ hx)
    · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp e
      intro x hx
      rcases List.mem_cons.mp hx with eq|hxt
      · simp [eq]
      · exact .tail _ (ih ht _ hxt)

/-- Extensional coverage up to reordering and removing duplicates. Numerators
stand for (u/width,v/height) on the rectangular lattice specified by a. -/
theorem coverage {a : Input} {s : List Site} (hs : ∀ z ∈ s, inGrid a z) :
    ∃ c ∈ bank a, ∀ z, z ∈ s ↔ ∃ t ∈ c, numerator a t = z := by
  let f := fun t => decide (numerator a t ∈ s)
  refine ⟨(grid a).filter f,subsets_exact _ _,?_⟩
  intro z
  constructor
  · intro hz
    obtain ⟨t,ht,h⟩ := (grid_exact a z).mp (hs z hz)
    exact ⟨t,List.mem_filter.mpr ⟨ht,by simp [f,h,hz]⟩,h⟩
  · rintro ⟨t,ht,rfl⟩
    exact of_decide_eq_true (List.mem_filter.mp ht).2

theorem bound_pr : Primrec bound := by
  have n : Primrec size := Primrec.nat_mul.comp width_pr height_pr
  have sq := Primrec.nat_mul.comp n n
  have q : Primrec q0 := Primrec.nat_mul.comp (Primrec.const 300) (Primrec.nat_mul.comp sq sq)
  exact Primrec.nat_mul.comp
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 12) sq) q)
    (Primrec.succ.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 8) q)
      (Primrec.nat_mul.comp (Primrec.const 3) n)))

theorem grid_pr : Primrec grid := by
  have nx := Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2)
    (Primrec.nat_mul.comp width_pr bound_pr))
  have ny := Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2)
    (Primrec.nat_mul.comp height_pr bound_pr))
  unfold grid
  apply Primrec.list_flatMap (Primrec.list_range.comp nx)
  unfold Primrec₂
  apply Primrec.list_map (Primrec.list_range.comp (ny.comp Primrec.fst))
  exact Primrec.to₂ ((Primrec.snd.comp Primrec.fst).pair Primrec.snd)

theorem subsets_pr : Primrec subsets := by
  let f := fun (_ : List Point) (p : Point × List Candidate) =>
    p.2 ++ p.2.map (fun l => p.1::l)
  have hf : Primrec₂ f := by
    unfold f Primrec₂
    apply Primrec.list_append.comp (Primrec.snd.comp Primrec.snd)
    apply Primrec.list_map (Primrec.snd.comp Primrec.snd)
    exact Primrec.to₂ (Primrec.list_cons.comp
      (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)
  exact Primrec.list_foldr Primrec.id (Primrec.const [[]]) hf

theorem bank_pr : Primrec bank := subsets_pr.comp grid_pr

def visit (test : Input → Candidate → Bool) (a : Input) (n : Nat) : Bool :=
  Nat.rec false (fun k prev => prev || test a ((bank a).getD k [])) n

def run (test : Input → Candidate → Bool) (a : Input) : Bool :=
  visit test a (bank a).length

theorem visit_spec (test : Input → Candidate → Bool) (a : Input) (n : Nat) :
    visit test a n = true ↔ ∃ i < n, test a ((bank a).getD i []) = true := by
  induction n with
  | zero => simp [visit]
  | succ n ih =>
    change (visit test a n || test a ((bank a).getD n [])) = true ↔ _
    rw [Bool.or_eq_true,ih]
    constructor
    · rintro (⟨i,hi,h⟩|h)
      · exact ⟨i,by omega,h⟩
      · exact ⟨n,by omega,h⟩
    · rintro ⟨i,hi,h⟩
      by_cases he : i = n
      · subst i; exact Or.inr h
      · exact Or.inl ⟨i,by omega,h⟩

theorem run_spec (test : Input → Candidate → Bool) (a : Input) :
    run test a = true ↔ ∃ c ∈ bank a, test a c = true := by
  rw [run,visit_spec]
  constructor
  · rintro ⟨i,h,e⟩
    simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,Option.getD_some] at e
    exact ⟨_,List.getElem_mem h,e⟩
  · rintro ⟨c,h,e⟩
    obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp h
    exact ⟨i,hi,by simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,eq,e]⟩

private theorem scan_computable {l : Input → List Candidate} (hl : Primrec l)
    {test : Input → Candidate → Bool} (ht : Computable₂ test) :
    Computable (fun a : Input => Nat.rec (motive:=fun _ => Bool) false
      (fun i prev => prev || test a ((l a).getD i [])) (l a).length) := by
  let f := fun (a : Input) (s : Nat × Bool) => s.2 || test a ((l a).getD s.1 [])
  have h : Computable₂ f := by
    unfold f Computable₂
    exact Primrec.or.to_comp.comp (Computable.snd.comp Computable.snd)
      (ht.comp Computable.fst ((Primrec.list_getD ([] : Candidate)).to_comp.comp
        (hl.to_comp.comp Computable.fst) (Computable.fst.comp Computable.snd)))
  exact Computable.nat_rec (Primrec.list_length.comp hl).to_comp (Computable.const false) h

theorem run_computable {test : Input → Candidate → Bool} (ht : Computable₂ test) :
    Computable (run test) := by
  unfold run visit
  exact scan_computable bank_pr ht

end Arena.Bank
