import Arena.FiniteSupport
import Arena.FiniteTables
import Arena.Representatives

/-! A semidecision certificate for stabilization of a physical list.
A periodic upper solution may be overridden, upwards or downwards, on
a finite set. Both the torus and every changed physical star are checked.
On backgrounds with an activatable representative the certificate is complete. -/

namespace Arena.Finite

variable {b c v w : Field} {p q : Nat} {xs : List (Site × Nat)}

def HasPatch (b : Field) (p q : Nat) (xs : List (Site × Nat)) : Prop :=
  ∃ (v w : Field) (places : List Site), Axial v p q ∧ Stabilizer b v ∧
    Stabilizer (deposit b xs) w ∧ ∀ x, x ∉ places → w x = v x

theorem HasPatch.survives (patch : HasPatch b p q xs) :
    ¬ InfiniteAt (deposit b xs) O := by
  obtain ⟨_,w,_,_,_,hw,_⟩ := patch
  exact fun h => no_explosion_iff.mpr ⟨w,hw⟩ (propagates h)

private theorem list_eq (eq : Represents b c v) (xs : List (Site × Nat)) :
    Represents (deposit b xs) (deposit c xs) v := by
  induction xs with
  | nil => exact eq
  | cons a xs ih =>
    intro x
    have := ih x
    simp only [deposit,add]
    omega

theorem transport (eq : Represents b c v) {M : Nat} (small : ∀ x, v x ≤ M)
    (hw : Stabilizer b w) : Stabilizer c (fun x => w x + M - v x) := by
  intro x
  have e := eq x
  have h := hw x
  have := small x
  have := small (E x)
  have := small (W x)
  have := small (N x)
  have := small (S x)
  simp only [incoming] at h e ⊢
  omega

theorem liftStabilizer (eq : Represents b c v) (hw : Stabilizer c w) :
    Stabilizer b (fun x => v x + w x) := by
  intro x
  have e := eq x
  have h := hw x
  simp only [incoming] at h e ⊢
  omega

/-- Only the decision, not a purported translation of the physical sequence. -/
theorem equivalentLists (eq : Represents b c v) {M : Nat} (small : ∀ x, v x ≤ M)
    (xs : List (Site × Nat)) :
    (¬ Explodes (deposit b xs)) ↔ ¬ Explodes (deposit c xs) := by
  rw [no_explosion_iff,no_explosion_iff]
  constructor
  · rintro ⟨u,hu⟩
    exact ⟨_,transport (list_eq eq xs) small hu⟩
  · rintro ⟨u,hu⟩
    exact ⟨_,liftStabilizer (list_eq eq xs) hu⟩

private theorem seedSquare (per : Axial b p q) (hp : 0 < p) (hq : 0 < q)
    (act : ∃ s, Activates b s) : ∃ r t, testSquare b p q r t = true := by
  have hits := (passesForts_iff_square per hp hq).mp
    ((passesForts_iff_activates per hp hq).mpr act)
  let r := fortRadius p q + p + q
  refine ⟨r,(testSquare_iff_hits per hp hq (by unfold r; omega) (by unfold r; omega)).mpr ?_⟩
  intro F hf
  obtain ⟨x,hx,h⟩ := hits F hf
  refine ⟨x,?_,h⟩
  rw [mem_fortSquare] at hx ⊢
  unfold r
  omega

theorem patch_of_representative (per : Axial b p q) (hp : 0 < p) (hq : 0 < q)
    (rep : FortRepresentative b p q) (hn : ¬ InfiniteAt (deposit b xs) O) :
    HasPatch b p q xs := by
  obtain ⟨c,v,pv,eq,stable,act⟩ := rep
  obtain ⟨u,pu,repU,small⟩ := eq.normalized stable pv hp hq
  have pc := residual_axial per pu
  rw [repU.residual] at pc
  obtain ⟨r,t,test⟩ := seedSquare pc hp hq act
  have survives := (equivalentLists repU small xs).mp (fun h => hn (h O))
  obtain ⟨w,hw⟩ := odometer_of_not_explodes survives
  have upper : Stabilizer b u := by
    intro x
    have := repU x
    have := stable x
    omega
  refine ⟨u,fun x => u x + w x,fortSquare (supportSize xs p q r t),pu,upper,
    liftStabilizer (list_eq repU xs) hw.1,?_⟩
  intro x hx
  obtain ⟨k,hk⟩ := hw.2 x
  have z : ¬ 0 < count (deposit c xs) k x :=
    fun h => hx (support_bound stable pc hp hq test survives h)
  dsimp only
  omega

def overlay (u : Field) (patch : Table) : Field := fun x =>
  if x ∈ patch.map Prod.fst then lookup patch x else u x

def affected (xs patch : Table) : List Site :=
  xs.map Prod.fst ++ (patch.map Prod.fst).flatMap (fun x => [x,E x,W x,N x,S x])

def check (b v : Field) (sites : List Site) : Bool :=
  sites.all (fun x => decide (b x + incoming v x ≤ 4*v x + 3))

theorem check_spec (b v : Field) (sites : List Site) :
    check b v sites = true ↔ ∀ x ∈ sites, b x + incoming v x ≤ 4*v x + 3 := by
  simp only [check,List.all_eq_true,decide_eq_true_eq]

theorem check_reps (per : Axial b p q) (pv : Axial v p q) (hp : 0 < p) (hq : 0 < q) :
    check b v (residuesBox p q) = true ↔ Stabilizer b v := by
  rw [check_spec]
  constructor
  · intro test x
    have h := test _ (repOf_mem hp hq x)
    simp only [repOf,pv.reduce hp hq x,per.reduce hp hq x,pv.incomes.reduce hp hq x] at h
    exact h
  · exact fun h x _ => h x

theorem check_affected (b : Field) {v : Field} (hv : Stabilizer b v) (xs patch : Table) :
    check (deposit b xs) (overlay v patch) (affected xs patch) = true ↔
      Stabilizer (deposit b xs) (overlay v patch) := by
  rw [check_spec]
  constructor
  · intro test x
    by_cases atX : x ∈ affected xs patch
    · exact test x atX
    have notSrc : ∀ a ∈ xs, a.1 ≠ x := fun a ha e =>
      atX (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨a,ha,e⟩)))
    have eq (z : Site) (h : x = z ∨ Adj x z) : overlay v patch z = v z := by
      have off : z ∉ patch.map Prod.fst := by
        intro hz
        apply atX
        refine List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨z,hz,?_⟩))
        rcases h with rfl|e
        · simp
        · have rev := e.symm
          simp only [Adj] at rev
          simp only [List.mem_cons,List.not_mem_nil,or_false]
          exact Or.inr rev
      exact ite_eq_right off
    rw [deposit_outside _ _ _ notSrc,eq x (.inl rfl)]
    have hi : incoming (overlay v patch) x = incoming v x := by
      unfold incoming
      rw [eq _ (.inr (.inl rfl)),eq _ (.inr (.inr (.inl rfl))),
        eq _ (.inr (.inr (.inr (.inl rfl)))),eq _ (.inr (.inr (.inr (.inr rfl))))]
    rw [hi]
    exact hv x
  · exact fun h x _ => h x

def tabulate (u : Field) (sites : List Site) : Table := sites.map (fun x => (x,u x))

theorem lookup_tabulate (u : Field) (sites : List Site) (x : Site) (hx : x ∈ sites) :
    lookup (tabulate u sites) x = u x := by
  induction sites with
  | nil => contradiction
  | cons y ys ih =>
    change (if x = y then u y else lookup (tabulate u ys) x) = _
    split
    · subst x; rfl
    · rename_i h; exact ih ((List.mem_cons.mp hx).resolve_left h)

theorem overlay_tabulate (v w : Field) (sites : List Site) (h : ∀ x, x ∉ sites → w x = v x) :
    overlay v (tabulate w sites) = w := by
  funext x
  simp only [overlay,tabulate,List.map_map,Function.comp_def]
  split
  · exact lookup_tabulate w sites x (by simpa using ‹x ∈ sites.map (fun x => x)›)
  · exact (h x (by simpa using ‹x ∉ sites.map (fun x => x)›)).symm

def tile (p q : Nat) (tab : Table) := periodicLabels p q (lookup tab)

theorem tile_tabulate (pv : Axial v p q) (hp : 0 < p) (hq : 0 < q) :
    tile p q (tabulate v (residuesBox p q)) = v := by
  funext x
  rw [tile,periodicLabels,lookup_tabulate v _ _ (repOf_mem hp hq x)]
  exact pv.reduce hp hq x

def patchTest (b : Field) (p q : Nat) (xs : Table) (cert : Table × Table) : Bool :=
  let v := tile p q cert.1
  check b v (residuesBox p q) &&
    check (deposit b xs) (overlay v cert.2) (affected xs cert.2)

/-- The finite certificate test is exact for HasPatch, unconditionally. -/
theorem patchTest_iff (per : Axial b p q) (hp : 0 < p) (hq : 0 < q) (xs : Table) :
    (∃ cert, patchTest b p q xs cert = true) ↔ HasPatch b p q xs := by
  constructor
  · rintro ⟨⟨t,u⟩,h⟩
    let v := tile p q t
    have pv : Axial v p q := periodicLabels_axial p q _
    simp only [patchTest,Bool.and_eq_true] at h
    have both := h
    have hv := (check_reps per pv hp hq).mp both.1
    have stable := (check_affected b hv xs u).mp both.2
    exact ⟨v,_,u.map Prod.fst,pv,hv,stable,fun _ h => ite_eq_right h⟩
  · rintro ⟨v,w,sites,pv,hv,hw,off⟩
    refine ⟨(tabulate v (residuesBox p q),tabulate w sites),?_⟩
    simp only [patchTest,tile_tabulate pv hp hq,Bool.and_eq_true,check_reps per pv hp hq]
    refine ⟨hv,(check_affected b hv xs _).mpr ?_⟩
    rw [overlay_tabulate v w sites off]
    exact hw

end Arena.Finite
