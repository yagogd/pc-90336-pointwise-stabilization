import Arena.FinitePass
import Arena.TiltLocked

/-! A finite list of candidate cylinder rates. On each directed edge
we enumerate a bounded symbol and whether its lower bound is tight.
One solution per consistent system suffices: the lock forces all its
solutions to have the same rate. -/

namespace Arena.Finite

open Slope

variable {b : Field} {p q R B : Nat} {t v : Site} {n k d a : Int}
  {l : Template} {F H : Signed}

def rateLimit (p q : Nat) (t : Site) (R : Nat) : Nat :=
  Scaled.limit p q (R * radius (normal t))

def directionRows (t : Site) (R : Nat) : Linear.System :=
  roomRows t (-1) 0 1 ++ [Linear.le (Linear.var 2) (Linear.const R)]

def edgeRows (p q : Nat) (z : Edge) (r : Int) (tight : Bool) : Linear.System :=
  let diff := Linear.sub (levelForm p q z.2) (levelForm p q z.1)
  bif tight then Linear.eq (Linear.const r) diff else [Linear.le (Linear.const r) diff]

def options (p q B : Nat) (z : Edge) : List Linear.System :=
  (List.range (2*B+1)).flatMap fun i : Nat =>
    [edgeRows p q z ((i:Int)-B) false,edgeRows p q z ((i:Int)-B) true]

def combinations (p q B : Nat) (t : Site) (R : Nat) (es : List Edge) : List Linear.System :=
  es.foldr (fun z tail => (options p q B z).flatMap (fun s =>
    tail.map (fun r => s ++ r))) [directionRows t R]

def chosen (p q : Nat) (l : Template) (k : Int) (F : Signed) (z : Edge) :=
  edgeRows p q z (l z.1 z.2) (decide (k*l z.1 z.2 = F z.2 - F z.1))

def lockedRows (p q : Nat) (t : Site) (R : Nat) (l : Template) (k : Int) (F : Signed) :=
  (edges p q).flatMap (chosen p q l k F) ++ directionRows t R

def rateCandidate (R : Nat) (s : Linear.System) : Int × Int :=
  let w := Linear.build s
  let a := Linear.read w.2 2
  if 0 < w.1 ∧ 0 ≤ a ∧ a ≤ w.1 * R then (a,w.1) else (0,1)

def rateList (p q : Nat) (t : Site) (R : Nat) : List (Int × Int) :=
  (0,1) :: (combinations p q (rateLimit p q t R) t R (edges p q)).map (rateCandidate R)

theorem directionRows_iff (hd : 0 < d) (t : Site) (R : Nat) (u : Nat → Int) :
    (∀ r ∈ directionRows t R, Linear.Holds r d u) ↔
      speed u = times (u 2) (normal t) ∧ 0 ≤ u 2 ∧ u 2 ≤ d*R := by
  rw [directionRows,Linear.holds_append,roomRows_spec t (-1) 0 1 d u]
  simp [hd,Int.mul_comm d,and_assoc]

theorem edgeRows_mem (p q : Nat) (z : Edge) (h : a.natAbs ≤ B) (tight : Bool) :
    edgeRows p q z a tight ∈ options p q B z := by
  apply List.mem_flatMap.mpr
  refine ⟨(a+B).toNat,List.mem_range.mpr (by omega),?_⟩
  have eq : ((a+B).toNat : Int) - B = a := by omega
  rw [eq]
  cases tight <;> simp

theorem combinations_mem (t : Site) (R : Nat) {es : List Edge}
    (vals : ∀ z ∈ es, (l z.1 z.2).natAbs ≤ B) :
    es.flatMap (chosen p q l k F) ++ directionRows t R ∈ combinations p q B t R es := by
  induction es with
  | nil => exact List.mem_cons_self ..
  | cons z es ih =>
    rw [List.flatMap_cons,List.append_assoc]
    have m : chosen p q l k F z ∈ options p q B z :=
      edgeRows_mem _ _ _ (vals _ (List.mem_cons_self ..)) _
    exact List.mem_flatMap.mpr ⟨_,m,List.mem_map.mpr ⟨_,
      ih (fun a h => vals a (List.mem_cons_of_mem _ h)),rfl⟩⟩

theorem lockedRows_mem (hp : 0 < p) (hq : 0 < q)
    (mk : Mark b p q t n k l F) (bound : n ≤ k*R) :
    lockedRows p q t R l k F ∈ combinations p q (rateLimit p q t R) t R (edges p q) := by
  have hv : (radius (times n (normal t)) : Int) ≤ k * (R * radius (normal t) : Nat) := by
    have := mk.nonneg
    rw [radius_times,Int.natCast_mul,Int.natCast_mul,show (n.natAbs : Int) = n by omega,
      ← Int.mul_assoc]
    exact Int.mul_le_mul_of_nonneg_right bound (Int.natCast_nonneg _)
  apply combinations_mem
  intro z hz
  exact Scaled.symbol_bound hp hq mk.pos mk.aff (Scaled.defect mk.fit mk.valid mk.pos) hv
    mk.fit (mk.valid _) (edges_adj hz)

private theorem flat_iff {α β : Type} {s : List α} {g : α → List β} {P : β → Prop} :
    (∀ x ∈ s.flatMap g, P x) ↔ ∀ a ∈ s, ∀ x ∈ g a, P x := by
  constructor
  · intro h a ha x hx
    exact h x (List.mem_flatMap.mpr ⟨a,ha,hx⟩)
  · intro h x hx
    obtain ⟨a,ha,hx⟩ := List.mem_flatMap.mp hx
    exact h a ha x hx

theorem chosen_iff (p q : Nat) (l : Template) (k : Int) (F : Signed) (z : Edge)
    (d : Int) (u : Nat → Int) :
    (∀ r ∈ chosen p q l k F z, Linear.Holds r d u) ↔
      d*l z.1 z.2 ≤ unpack p q u z.2 - unpack p q u z.1 ∧
      (k*l z.1 z.2 = F z.2 - F z.1 →
        d*l z.1 z.2 = unpack p q u z.2 - unpack p q u z.1) := by
  by_cases e : k*l z.1 z.2 = F z.2 - F z.1
  · simp only [chosen,show decide (k*l z.1 z.2 = F z.2 - F z.1) = true from decide_eq_true e,
      edgeRows,Bool.cond_true]
    rw [Linear.holds_eq,Linear.val_const,Linear.val_sub,levelForm_val,levelForm_val,
      Int.mul_comm (l z.1 z.2) d]
    exact ⟨fun h => ⟨Int.le_of_eq h,fun _ => h⟩,fun h => h.2 e⟩
  · simp [chosen,edgeRows,e,Int.mul_comm d]

def Coincides (l : Template) (k : Int) (F : Signed) (d : Int) (H : Signed) : Prop :=
  ∀ x y, Tight l k F x y → d*l x y = H y - H x

theorem lockedRows_iff (hp : 0 < p) (hq : 0 < q) (hl : TPeriodic p q l)
    (af : Affine p q v F) (t : Site) (R : Nat) (k : Int) (hd : 0 < d) (u : Nat → Int) :
    (∀ r ∈ lockedRows p q t R l k F, Linear.Holds r d u) ↔
      (Fits l d (unpack p q u) ∧ Coincides l k F d (unpack p q u)) ∧
      speed u = times (u 2) (normal t) ∧ 0 ≤ u 2 ∧ u 2 ≤ d*R := by
  rw [lockedRows,Linear.holds_append,directionRows_iff hd,flat_iff]
  simp only [chosen_iff]
  apply and_congr_left'
  let H := unpack p q u
  let P := fun x y => d*l x y ≤ H y-H x ∧ (k*l x y = F y-F x → d*l x y = H y-H x)
  have lift (x y i : Site) (e : Adj x y) (h : P x y) :
      P (moveBy p q i x) (moveBy p q i y) := by
    have ah : Affine p q (speed u) H := unpack_affine hp hq u
    unfold P
    rw [hl _ _ i e,inc_move af,inc_move ah]
    exact h
  rw [on_edges hp hq P lift]
  constructor
  · intro h
    exact ⟨fun x y e => (h x y e).1,fun x y e => (h x y e.1).2 e.2⟩
  · rintro ⟨fit,same⟩ x y e
    exact ⟨fit x y e,fun a => same x y ⟨e,a⟩⟩

theorem lockedRows_feasible (hp : 0 < p) (hq : 0 < q) (mk : Mark b p q t n k l F)
    (bound : n ≤ k*R) : Linear.Feasible (lockedRows p q t R l k F) := by
  refine ⟨k,mk.pos,pack q (times n (normal t)) n F,?_⟩
  rw [lockedRows_iff hp hq mk.periodic mk.aff t R k mk.pos,unpack_pack hp hq mk.aff]
  exact ⟨⟨mk.fit,fun _ _ e => e.2⟩,rfl,mk.nonneg,bound⟩

theorem locked_ratio (mk : Mark b p q t n k l F)
    (ah : Affine p q (times a (normal t)) H) (same : Coincides l k F d H) :
    a*k = n*d := by
  have fixed : FixedOn l k F (fun x => k*H x + -d*F x) := by
    intro x y e
    have h1 := congrArg (fun z => d*z) e.2
    have h2 := congrArg (fun z => k*z) (same x y e)
    have mul : d*(k*l x y) = k*(d*l x y) := by grind
    rw [Int.mul_sub,mul] at h1
    rw [Int.mul_sub] at h2
    dsimp only
    rw [Int.neg_mul,Int.neg_mul]
    omega
  have reverse : FixedOn l k F (fun x => (-k)*H x + d*F x) := by
    intro x y e
    have := fixed x y e
    simp only [Int.neg_mul] at this ⊢
    omega
  have ap := (ah.scale k).add (mk.aff.scale (-d))
  have an := (ah.scale (-k)).add (mk.aff.scale d)
  rw [scalar_mix] at ap an
  have h1 : ¬ 0 < k*a + -d*n := fun h => mk.lock _ _ h ap fixed
  have h2 : ¬ 0 < -k*a + d*n := fun h => mk.lock _ _ h an reverse
  rw [Int.neg_mul] at h1 h2
  rw [Int.mul_comm a,Int.mul_comm n]
  omega

theorem rateList_zero (p q : Nat) (t : Site) (R : Nat) :
    (0,1) ∈ rateList p q t R := List.mem_cons_self ..

theorem rateList_bounds {r : Int × Int} (h : r ∈ rateList p q t R) :
    0 < r.2 ∧ 0 ≤ r.1 ∧ r.1 ≤ r.2*R := by
  rcases List.mem_cons.mp h with e|h
  · subst r; simp
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp h
  dsimp only [rateCandidate]
  split
  · assumption
  · simp

theorem rateList_mark (hp : 0 < p) (hq : 0 < q)
    (mk : Mark b p q t n k l F) (bound : n ≤ k*R) :
    ∃ r ∈ rateList p q t R, r.1*k = n*r.2 ∧
      ∃ H, Affine p q (times r.1 (normal t)) H ∧ Fits l r.2 H ∧ Coincides l k F r.2 H := by
  let s := lockedRows p q t R l k F
  let w := Linear.build s
  let u := Linear.read w.2
  have hw : Linear.Valid s w := Linear.build_spec (lockedRows_feasible hp hq mk bound)
  obtain ⟨⟨fit,same⟩,eq,nonneg,le⟩ :=
    (lockedRows_iff hp hq mk.periodic mk.aff t R k hw.1 u).mp hw.2
  have aff := unpack_affine hp hq u
  rw [eq] at aff
  have cand : rateCandidate R s = (u 2,w.1) := by
    unfold rateCandidate
    exact ite_eq_left (show 0 < w.1 ∧ 0 ≤ u 2 ∧ u 2 ≤ w.1*R from ⟨hw.1,nonneg,le⟩)
  exact ⟨_,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨s,lockedRows_mem hp hq mk bound,cand⟩),
    locked_ratio mk aff same,_,aff,fit,same⟩

end Arena.Finite
