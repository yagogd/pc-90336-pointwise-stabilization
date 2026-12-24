import Arena.PointTransverse

/-!
Redirect any non-total forbidden offer to a prescribed transverse test.
The geometry is used only to bound the actual lifted mask in each
upper slice. No equality of tie-breakers from different faces is assumed.
-/
namespace Arena.Point

open Arena.Slope

variable {b c : Field} {a f g h : Signed} {P I : Site → Prop}
    {p q : Nat} {n m x y z u X Y v : Site} {dual : Bool}

def Cuttable (a : Signed) (P : Site → Prop) (u : Site) : Prop :=
  ∀ x, P x → ∃ M : Site → Prop, M x ∧ (∀ y, M y → P y) ∧ (∀ y, M y → SQuota a M y) ∧
    ∀ B : Nat, ∀ T : Site, 0 < projection T u → ∀ r : Int, ∃ d : Nat,
      ∀ y, M y → (projection (perp u) y).natAbs ≤ B → r ≤ projection T y → radius y ≤ d

theorem WedgeMasks.cuttable (h : WedgeMasks a P X Y)
    (nx : 0 ≤ projection X u) (ny : 0 ≤ projection Y u) : Cuttable a P u := by
  intro x hx
  obtain ⟨M,sub,cover,quota,away⟩ := h (radius x)
  refine ⟨M,cover x (Nat.le_refl _) hx,sub,quota,?_⟩
  intro B T pos r
  obtain ⟨l,u⟩ := tilted_floor T pos nx B r
  obtain ⟨k,v⟩ := tilted_floor T pos ny B r
  obtain ⟨d,h⟩ := away (min l k)
  refine ⟨d,?_⟩
  intro y my thin ht
  have := u y thin ht
  have := v y thin ht
  exact h _ my (by omega) (by omega)

theorem Offered.cut_primary (h : Offered a p q X Y dual I) (hp : 0 < p) (hq : 0 < q)
    (pos : 0 < projection Y u) : Cuttable a (Indexed p q I) u := by
  obtain ⟨H,⟨L,first⟩,_⟩ := h
  obtain ⟨D,hd⟩ := finite_label hp hq H
  intro x hx
  let k := primary p q Y H x
  let M (y : Site) := Indexed p q I y ∧ k ≤ primary p q Y H y
  have quota (y : Site) (hy : M y) : SQuota a M y := by
    apply (first y hy.1).mono
    intro z _ h
    obtain ⟨hz,high,_⟩ := allowed_iff.mp h
    exact ⟨hz,Int.le_trans hy.2 high⟩
  refine ⟨M,⟨hx,Int.le_refl _⟩,fun _ e => e.1,quota,?_⟩
  intro B T high r
  obtain ⟨l,lower⟩ := tilted_floor T high (Int.le_of_lt pos) B r
  have det : determinant (perp u) Y ≠ 0 := by rw [perp_det]; omega
  let R := B+l.natAbs+D+k.natAbs
  refine ⟨(radius (perp u)+radius Y)*R,?_⟩
  intro z mz thin hz
  have := lower _ thin hz
  have := hd z
  have top := mz.2
  unfold primary at top
  apply NearBox.radius_bound det
  unfold NearBox R
  omega

theorem Offered.cuttable (h : Offered a p q X Y dual I) (hp : 0 < p) (hq : 0 < q)
    (det : determinant X Y ≠ 0) (nx : 0 ≤ projection X u) (ny : 0 ≤ projection Y u)
    (simple : dual = false → 0 < projection Y u) : Cuttable a (Indexed p q I) u := by
  cases dual with
  | false => exact h.cut_primary hp hq (simple rfl)
  | true => exact (h.wedge hp hq det).cuttable nx ny

theorem SQuota.natural (eq : ∀ x, a x = (c x : Int)) (h : SQuota a P x) :
    Quota c P x := by
  unfold SQuota at h
  rw [eq] at h
  unfold Quota
  omega

theorem Cuttable.redirect (h : Cuttable a P u) (eq : ∀ x, a x = (c x : Int))
    (hp : 0 < p) (hq : 0 < q) (per : Axial c p q)
    (ne : ∃ x, P x) (width : Narrow P m) (nm : m ≠ O) (orth : projection m u = 0)
    (U T : Site) (positive : 0 < projection T u) (test : Bool) :
    ReverseOffer c p q U T test := by
  obtain ⟨x,hx⟩ := ne
  obtain ⟨M,mx,sub,quota,cap⟩ := h _ hx
  have nu : u ≠ O := by intro e; simp [e,projection,O] at positive
  obtain ⟨B,hB⟩ := width.component_bound nu nm orth x
  let C := Reach M x
  have root : C x := .base mx
  have closed (y : Site) (hy : C y) : Quota c C y := by
    apply (SQuota.natural eq (quota y hy.finish)).mono
    exact fun z e hz => hy.step e hz
  have tail : FiniteSlice C T := by
    intro r
    obtain ⟨d,m⟩ := cap B T positive r
    exact ⟨d,fun y hy high => m _ hy.finish (hB y (hy.mono sub)) high⟩
  exact slice_offer per hp hq root closed tail U test

/-- A forbidden partial family either extends to a total one for the same
axis or it forces the test for every transverse orientation. -/
theorem redirect (phase : PhaseData b c p q f) (rec' : Recurrent c)
    (pol : Polar c u) (det : determinant X Y ≠ 0)
    (nx : 0 ≤ projection X u) (ny : 0 ≤ projection Y u)
    (simple : dual = false → 0 < projection Y u)
    (h : ReverseOffer c p q X Y dual)
    (U T : Site) (positive : 0 < projection T u) (test : Bool) :
    TotalOffer (res b f) p q X Y dual ∨ ReverseOffer c p q U T test := by
  obtain ⟨I,ne,offer⟩ := (signed_iff phase.residual).mpr h
  let P := Indexed p q I
  have active : ∃ x, P x := ne
  have supp : Supported c P := offer.supported phase.residual
  by_cases other : Winds (fun x => ¬ P x) p q
  · have wind := supp.winds active rec' phase.hp phase.hq
    obtain ⟨m,nm,thin,_⟩ := parallel_walls phase.hp phase.hq (indexed_per p q I)
      (indexed_per p q I).compl (fun _ a h => h a) wind other
    have orth := pol.orthogonal phase.stable supp nm thin
    exact .inr ((offer.cuttable phase.hp phase.hq det nx ny simple).redirect
      phase.residual phase.hp phase.hq phase.per active thin.1 nm orth U T positive test)
  · have stable (x : Site) : res b f x ≤ 3 := by
      rw [phase.residual]
      have := phase.stable x
      omega
    exact .inl (offer.fill stable phase.hp phase.hq other)

/-- The segment application does not presume a positive longitudinal
component. In a simple test it is sufficient to control Y. -/
theorem redirect_simple (phase : PhaseData b c p q f) (rec' : Recurrent c)
    (pol : Polar c u) (ny : 0 < projection Y u)
    (h : ReverseOffer c p q X Y false) (U : Site) (test : Bool) :
    TotalOffer (res b f) p q X Y false ∨ ReverseOffer c p q U Y test := by
  obtain ⟨I,ne,offer⟩ := (signed_iff phase.residual).mpr h
  let P := Indexed p q I
  have active : ∃ x, P x := ne
  have supp : Supported c P := offer.supported phase.residual
  by_cases other : Winds (fun x => ¬ P x) p q
  · have wind := supp.winds active rec' phase.hp phase.hq
    obtain ⟨m,nm,thin,_⟩ := parallel_walls phase.hp phase.hq (indexed_per p q I)
      (indexed_per p q I).compl (fun _ a h => h a) wind other
    have orth := pol.orthogonal phase.stable supp nm thin
    exact .inr ((offer.cut_primary phase.hp phase.hq ny).redirect
      phase.residual phase.hp phase.hq phase.per active thin.1 nm orth U Y ny test)
  · have stable (x : Site) : res b f x ≤ 3 := by
      rw [phase.residual]
      have := phase.stable x
      omega
    exact .inl (offer.fill stable phase.hp phase.hq other)

end Arena.Point
