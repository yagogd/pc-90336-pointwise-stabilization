import Arena.PointLabels

/-!
A last-increase invariant. For a finite sequence of rises, whenever the
current profile lies below f+K, the classes at level K allow the prescribed
offer relative to the original residual. This is stronger than excluding
cycles: it includes every attained top layer at every intermediate time.
-/
namespace Arena.Point

open Arena.Slope

variable {b : Field} {f g h : Signed} {p q : Nat} {n x y z u X Y v : Site}
variable {I J : Site → Prop} {dual : Bool} {K : Int}

def Layer (f g : Signed) (K : Int) (r : Site) : Prop := g r - f r = K

theorem layer_rep (hp : 0 < p) (hq : 0 < q)
    (af : Affine p q v f) (ag : Affine p q v g) (K : Int) (x : Site) :
    Layer f g K (repOf p q x) ↔ g x - f x = K := by
  unfold Layer
  have := af.expand hp hq x
  have := ag.expand hp hq x
  omega

open scoped Classical in
noncomputable def piece (I : Site → Prop) (H L : Signed) (k : Int) : Signed :=
  fun x => if I x then H x + k else L x

theorem piece_left {r : Site} (e : I r) (H L : Signed) (k : Int) :
    piece I H L k r = H r + k := by simp [piece,e]

theorem piece_right {r : Site} (e : ¬ I r) (H L : Signed) (k : Int) :
    piece I H L k r = L r := by simp [piece,e]

def LabelGap (p q : Nat) (Y : Site) (H G : Signed) (k : Int) : Prop :=
  ∀ x y, Adj x y → G (repOf p q x) + (projection Y y - projection Y x) < H (repOf p q y) + k

theorem label_gap (hp : 0 < p) (hq : 0 < q) (Y : Site) (H G : Signed) :
    ∃ k, LabelGap p q Y H G k := by
  obtain ⟨A,hA⟩ := bound_list (fun r => (H r).natAbs) (residuesBox p q)
  obtain ⟨B,hB⟩ := bound_list (fun r => (G r).natAbs) (residuesBox p q)
  refine ⟨(A:Int)+B+radius Y+1,?_⟩
  intro x y e
  have := hA _ (repOf_mem hp hq y)
  have := hB _ (repOf_mem hp hq x)
  have := projection_step Y e
  omega

theorem combine_old {H G L M : Signed} {k : Int}
    (incl : ∀ t, I (repOf p q t) → J (repOf p q t))
    (ix : I (repOf p q x)) (h : Allowed p q X Y I H L x y) :
    Allowed p q X Y J (piece I H G k) (piece I L M 0) x y := by
  obtain ⟨iy,high,tie⟩ := h
  refine ⟨incl y iy,?_⟩
  rw [piece_left ix,piece_left iy,piece_left ix,piece_left iy]
  omega

private theorem combine_side {H G : Signed} {k : Int}
    (hp : 0 < p) (hq : 0 < q) (af : Affine p q v f) (ag : Affine p q v g)
    (a : SSide (res b f) p q X Y (Layer f g K) H)
    (d : SSide (res b g) p q X Y I G)
    (limit : ∀ t, raise g (Indexed p q I) t - f t ≤ K)
    (gap : LabelGap p q Y H G k) :
    SSide (res b f) p q X Y (Layer f (raise g (Indexed p q I)) K)
      (piece (Layer f g K) H G k) := by
  obtain ⟨L,old⟩ := a
  obtain ⟨M,cur⟩ := d
  let A := Layer f g K
  let B := Layer f (raise g (Indexed p q I)) K
  have before (t : Site) : A (repOf p q t) ↔ g t-f t = K := layer_rep hp hq af ag K t
  have after (t : Site) : B (repOf p q t) ↔ g t + flag (Indexed p q I) t - f t = K :=
    layer_rep hp hq af (affine_raise ag I) K t
  have cap (t : Site) : g t + flag (Indexed p q I) t - f t ≤ K := limit t
  have incl (t : Site) (ht : A (repOf p q t)) : B (repOf p q t) := by
    have := (before t).mp ht
    have := (flag_range (Indexed p q I) t).1
    have := cap t
    exact (after t).mpr (by omega)
  refine ⟨piece A L M 0,?_⟩
  intro x hx
  by_cases earlier : A (repOf p q x)
  · exact (old x earlier).mono (fun _ _ h => combine_old incl earlier h)
  have below := mt (before x).mpr earlier
  have final := (after x).mp hx
  have now : Indexed p q I x := by
    apply Classical.byContradiction
    intro e
    rw [flag_zero e] at final
    omega
  have level : g x - f x = K-1 := by rw [flag_one now] at final; omega
  let P := Allowed p q X Y I G M x
  let Q := Allowed p q X Y B (piece A H G k) (piece A L M 0) x
  have easy (y : Site) (adj : Adj x y) (hy : A (repOf p q y)) : Q y := by
    have e := gap x y adj
    refine ⟨incl _ hy,?_⟩
    rw [piece_right earlier,piece_left hy]
    exact ⟨Int.le_of_lt e,fun a => False.elim (Int.ne_of_lt e a)⟩
  have tied (y : Site) (lt : g y - f y = K-1) (py : P y) : Q y := by
    have no := mt (before y).mp (show g y-f y ≠ K by omega)
    have inside : Indexed p q I y := py.1
    have atTop := (after y).mpr (by rw [flag_one inside]; omega)
    refine ⟨atTop,?_⟩
    rw [piece_right earlier,piece_right no,piece_right earlier,piece_right no]
    exact py.2
  have budget (y : Site) (adj : Adj x y) :
      (off Q y:Int) + (g y - f y) ≤ (off P y:Int) + (K-1) := by
    have u := cap y
    have w := (flag_range (Indexed p q I) y).1
    have t := off_le_one Q y
    by_cases ly : g y - f y = K
    · have py : ¬ P y := by
        intro py
        have := flag_one (show Indexed p q I y from py.1)
        omega
      rw [off_true (easy _ adj ((before y).mpr ly)),off_false py]
      omega
    by_cases py : P y
    · by_cases less : g y - f y = K-1
      · rw [off_true (tied y less py)]
        omega
      · omega
    · rw [off_false py]
      omega
  have := budget (E x) (.inl rfl)
  have := budget (W x) (.inr (.inl rfl))
  have := budget (N x) (.inr (.inr (.inl rfl)))
  have := budget (S x) (.inr (.inr (.inr rfl)))
  have bound : SQuota (res b g) P x := cur x now
  change SQuota (res b f) Q x
  unfold SQuota res incoming at bound ⊢
  omega

theorem extend_layer (hp : 0 < p) (hq : 0 < q)
    (af : Affine p q v f) (ag : Affine p q v g)
    (a : Offered (res b f) p q X Y dual (Layer f g K))
    (d : Offered (res b g) p q X Y dual I)
    (limit : ∀ t, raise g (Indexed p q I) t - f t ≤ K) :
    Offered (res b f) p q X Y dual (Layer f (raise g (Indexed p q I)) K) := by
  obtain ⟨H,a1,a2⟩ := a
  obtain ⟨G,d1,d2⟩ := d
  obtain ⟨k,gap⟩ := label_gap hp hq Y H G
  exact ⟨_,combine_side hp hq af ag a1 d1 limit gap,
    fun e => combine_side hp hq af ag (a2 e) (d2 e) limit gap⟩

def Up (b : Field) (p q : Nat) (X Y : Site) (dual : Bool) (f g : Signed) : Prop :=
  ∃ I, (∃ x, I (repOf p q x)) ∧ Offered (res b f) p q X Y dual I ∧
    g = raise f (Indexed p q I)

theorem Up.le (a : Up b p q X Y dual f g) (x : Site) : f x ≤ g x := by
  obtain ⟨I,_,_,rfl⟩ := a
  have := (flag_range (Indexed p q I) x).1
  unfold raise
  omega

theorem Up.strict (a : Up b p q X Y dual f g) : ∃ x, f x < g x := by
  obtain ⟨I,⟨x,hx⟩,_,rfl⟩ := a
  exact ⟨x,by rw [raise,flag_one (show Indexed p q I x from hx)]; omega⟩

theorem Up.affine (a : Up b p q X Y dual f g) (hf : Affine p q v f) :
    Affine p q v g := by
  obtain ⟨I,_,_,rfl⟩ := a
  exact affine_raise hf I

inductive History (b : Field) (p q : Nat) (X Y : Site) (dual : Bool) (f : Signed) : Signed → Prop
  | start : History b p q X Y dual f f
  | next {g h : Signed} : History b p q X Y dual f g → Up b p q X Y dual g h →
      History b p q X Y dual f h

theorem History.affine (a : History b p q X Y dual f g) (hf : Affine p q v f) :
    Affine p q v g := by
  induction a with
  | start => exact hf
  | next _ step ih => exact step.affine ih

theorem History.top (a : History b p q X Y dual f g)
    (hp : 0 < p) (hq : 0 < q) (hf : Affine p q v f)
    (pos : 0 < K) (limit : ∀ t, g t-f t ≤ K) :
    Offered (res b f) p q X Y dual (Layer f g K) := by
  induction a with
  | start =>
    have empty (x : Site) : ¬ Layer f f K (repOf p q x) := by unfold Layer; omega
    exact ⟨fun _ => 0,⟨fun _ => 0,fun x h => False.elim (empty x h)⟩,
      fun _ => ⟨fun _ => 0,fun x h => False.elim (empty x h)⟩⟩
  | next a step ih =>
    have prev := ih (fun t => by have := step.le t; have := limit t; omega)
    obtain ⟨I,_,d,rfl⟩ := step
    exact extend_layer hp hq hf (a.affine hf) prev d limit

theorem History.total (a : History b p q X Y dual f g)
    (hp : 0 < p) (hq : 0 < q) (hf : Affine p q v f)
    (pos : 0 < K) (same : ∀ t, g t-f t = K) : TotalOffer (res b f) p q X Y dual := by
  have all : Layer f g K = (fun _ => True) :=
    funext fun x => propext ⟨fun _ => trivial,fun _ => same x⟩
  have top := a.top hp hq hf pos (fun t => Int.le_of_eq (same _))
  rwa [all] at top

end Arena.Point
