import Arena.PointOffers

/-!
Contacts cannot escape along a zero-cost coordinate at the upper cylinder
mean if the transverse normal is forbidden. We use a recurring residue
and projection, not a subsequential limit of whole configurations.
-/
namespace Arena.Point

variable {b : Field} {P Q : Site → Prop} {p q : Nat} {n x y z X Y : Site}

/-- Finite pigeonhole with a numeric unboundedness criterion. -/
private theorem unbounded_key {α : Type} (keys : List α) (key : Site → α)
    (w : Site → Int) (large : ∀ M : Int, ∃ x, P x ∧ key x ∈ keys ∧ M ≤ w x) :
    ∃ x, P x ∧ ∀ M : Int, ∃ y, P y ∧ key y = key x ∧ M ≤ w y := by
  induction keys with
  | nil => obtain ⟨_,_,bad,_⟩ := large 0; contradiction
  | cons k ks ih =>
    by_cases first : ∀ M : Int, ∃ y, P y ∧ key y = k ∧ M ≤ w y
    · obtain ⟨x,hx,hk,_⟩ := first 0
      exact ⟨x,hx,by rw [hk]; exact first⟩
    · obtain ⟨B,hB⟩ := Classical.not_forall.mp first
      apply ih
      intro M
      obtain ⟨x,hx,e,big⟩ := large (max B M)
      have ne : key x ≠ k := fun he => hB ⟨x,hx,he,by omega⟩
      exact ⟨x,hx,(List.mem_cons.mp e).resolve_left ne,by omega⟩

theorem unbounded_strip_key (hp : 0 < p) (hq : 0 < q)
    (lo : Floored P X) (hi : Capped P X)
    (w : Site → Int) (large : ∀ M : Int, ∃ x, P x ∧ M ≤ w x) :
    ∃ x, P x ∧ ∀ M : Int, ∃ y, P y ∧ repOf p q y = repOf p q x ∧
      projection X y = projection X x ∧ M ≤ w y := by
  obtain ⟨a,l⟩ := lo
  obtain ⟨d,r⟩ := hi
  let keys := (residuesBox p q).flatMap fun t =>
    (List.range ((d-a).toNat+1)).map fun (k : Nat) => (t,a+(k : Int))
  let key (x : Site) := (repOf p q x,projection X x)
  have incl (x : Site) (hx : P x) : key x ∈ keys := by
    have := l x hx
    have := r x hx
    exact List.mem_flatMap.mpr ⟨_,repOf_mem hp hq x,List.mem_map.mpr
      ⟨(projection X x-a).toNat,List.mem_range.mpr (by omega),Prod.ext rfl (by simp only [key]; omega)⟩⟩
  obtain ⟨x,hx,unb⟩ := unbounded_key (P:=P) keys key w (fun M => by
    obtain ⟨z,hz,big⟩ := large M
    exact ⟨z,hz,incl z hz,big⟩)
  refine ⟨x,hx,?_⟩
  intro M
  obtain ⟨y,hy,e,h⟩ := unb M
  exact ⟨y,hy,congrArg Prod.fst e,congrArg Prod.snd e,h⟩

theorem projected_parallel {i j : Site} (ne : i ≠ O) (par : determinant i j = 0)
    (zero : projection n (disp p q i) = 0) : projection n (disp p q j) = 0 := by
  have a : i.1 * projection n (disp p q j) =
      j.1 * projection n (disp p q i) + n.2*q*determinant i j := by
    simp only [projection,disp,determinant]; grind
  have d : i.2 * projection n (disp p q j) =
      j.2 * projection n (disp p q i) - n.1*p*determinant i j := by
    simp only [projection,disp,determinant]; grind
  simp only [zero,par,Int.mul_zero,Int.add_zero,Int.sub_zero] at a d
  apply Classical.byContradiction
  intro h
  exact ne (Prod.ext ((Int.mul_eq_zero.mp a).resolve_right h)
    ((Int.mul_eq_zero.mp d).resolve_right h))

theorem loop_in_strip (hp : 0 < p) (hq : 0 < q) (rec' : Recurrent b)
    (support : Supported b P) (ne : ∃ x, P x) (lo : Floored P X) (hi : Capped P X) :
    ∃ i, i ≠ O ∧ Loop P p q i ∧ projection X (disp p q i) = 0 := by
  obtain ⟨a,ha⟩ := ne
  obtain ⟨F,fort,iffF⟩ := (support.component a).fort ⟨a,.base ha⟩
  obtain ⟨x,hx,large⟩ := unbounded_strip_key (P:=Reach P a) hp hq
      (lo.mono (fun _ h => h.finish)) (hi.mono (fun _ h => h.finish))
      (fun z => radius z) (fun M => by
        obtain ⟨z,hz,far⟩ := rec' _ fort M.toNat
        exact ⟨z,(iffF _).mp hz,by omega⟩)
  obtain ⟨y,hy,rep,eq,far⟩ := large ((radius x : Int)+1)
  obtain ⟨i,e⟩ := same_rep hp hq rep.symm
  have nz : i ≠ O := by
    intro hi
    have h : x = y := by simpa [hi,moveBy,O] using e
    rw [h] at far
    omega
  have mv := projection_move X p q i x
  rw [e] at mv
  exact ⟨i,nz,⟨x,e.symm ▸ (hx.symm.trans hy)⟩,by omega⟩

theorem strip_front (hb : Stable b) (rec' : Recurrent b) (per : Axial b p q)
    (hp : 0 < p) (hq : 0 < q) (nz : X ≠ O)
    (support : Supported b P) (ne : ∃ x, P x) (lo : Floored P X) (hi : Capped P X) :
    FullFront b X := by
  obtain ⟨i,ni,⟨x,a⟩,zero⟩ := loop_in_strip hp hq rec' support ne lo hi
  obtain ⟨F,fort,iffF⟩ := support.fort ne
  have w : Loop (Sweep F p q) p q i :=
    ⟨x,a.mono (fun y hy => ⟨O,by simpa [moveBy,O] using (iffF y).mpr hy⟩)⟩
  have other : Narrow (fun z => ¬ Sweep F p q z) X := by
    apply narrow_of_loops hp hq
    intro j h
    exact projected_parallel ni (loop_parallel hp hq (sweep_per F p q)
      (fun _ hp hq => hq hp) w h) zero
  obtain ⟨B,hB⟩ := sweepUp_full F hp hq X
  obtain ⟨A,hA⟩ := lo
  apply fill hb nz other (sweepUp_supported per fort X) A B _ hB
  rintro y ⟨j,hj,h⟩
  have := hA _ ((iffF _).mp hj)
  rw [projection_move] at this
  omega

def Tail (P : Site → Prop) (p q : Nat) (X Y x : Site) : Prop :=
  ∀ M : Int, ∃ i, P (moveBy p q i x) ∧ projection X (disp p q i) = 0 ∧
    M ≤ projection Y (moveBy p q i x)

theorem tail_occupied (hp : 0 < p) (hq : 0 < q) (lo : Floored P X) (hi : Capped P X)
    (escape : ¬ Capped P Y) : ∃ x, Tail P p q X Y x := by
  have large (M : Int) : ∃ x, P x ∧ M ≤ projection Y x := by
    apply Classical.byContradiction
    intro no
    exact escape ⟨M,fun x hx => Int.le_of_not_gt (fun h => no ⟨x,hx,Int.le_of_lt h⟩)⟩
  obtain ⟨x,_,h⟩ := unbounded_strip_key hp hq lo hi _ large
  refine ⟨x,?_⟩
  intro M
  obtain ⟨y,hy,rep,eq,far⟩ := h M
  obtain ⟨i,e⟩ := same_rep hp hq rep.symm
  have mv := projection_move X p q i x
  rw [e] at mv
  exact ⟨i,e.symm ▸ hy,by omega,by rw [e]; exact far⟩

/-- Only four neighbours matter. If one is absent from the tail, its
non-occurrence above a fixed height can be enforced simultaneously. -/
theorem tail_quota (per : Axial b p q) (K : Int)
    (h : ∀ x, P x → K ≤ projection Y x → Quota b P x)
    (hx : Tail P p q X Y x) : Quota b (Tail P p q X Y) x := by
  have ex (y : Site) : ∃ M : Int, ∀ i, P (moveBy p q i y) →
      projection X (disp p q i) = 0 → M ≤ projection Y (moveBy p q i y) → Tail P p q X Y y := by
    by_cases mem : Tail P p q X Y y
    · exact ⟨0,fun _ _ _ _ => mem⟩
    unfold Tail at mem
    obtain ⟨M,miss⟩ := Classical.not_forall.mp mem
    exact ⟨M,fun i a b c => False.elim (miss ⟨i,a,b,c⟩)⟩
  obtain ⟨g,hg⟩ := Classical.axiomOfChoice ex
  obtain ⟨B,hB⟩ := bound_list (fun y => (g y).toNat) [E x,W x,N x,S x]
  obtain ⟨i,hi,zero,high⟩ := hx (max K ((B : Int)+radius Y))
  apply (Quota.move per (h _ hi (by omega))).mono
  intro y a hy
  have mem : y ∈ [E x,W x,N x,S x] := by
    rcases a with rfl|rfl|rfl|rfl <;> simp
  have := hB y mem
  have step := projection_step Y (adj_move a.symm p q i)
  exact hg y i hy zero (by omega)

/-- A strip of possible contacts may have arbitrary finite width depending
on the field. No uniform width is used in this exclusion. -/
theorem no_strip_escape (hb : Stable b) (rec' : Recurrent b) (per : Axial b p q)
    (hp : 0 < p) (hq : 0 < q) (nz : X ≠ O) (blocked : ¬ FullFront b X)
    (lo : Floored P X) (hi : Capped P X) (K : Int)
    (h : ∀ x, P x → K ≤ projection Y x → Quota b P x) : Capped P Y := by
  apply Classical.byContradiction
  intro escape
  obtain ⟨L,lower⟩ := lo
  obtain ⟨H,upper⟩ := hi
  have limits (x : Site) (hx : Tail P p q X Y x) : L ≤ projection X x ∧ projection X x ≤ H := by
    obtain ⟨i,e,gap,_⟩ := hx 0
    have a := lower _ e
    have d := upper _ e
    rw [projection_move] at a d
    omega
  exact blocked (strip_front hb rec' per hp hq nz (quota_supported (fun _ => tail_quota per K h))
      (tail_occupied hp hq ⟨L,lower⟩ ⟨H,upper⟩ escape)
      ⟨L,fun x hx => (limits x hx).1⟩ ⟨H,fun x hx => (limits x hx).2⟩)

end Arena.Point
