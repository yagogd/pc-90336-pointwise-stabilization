import Arena.FinitePhase
import Arena.FiniteScaled

/-! Bounded template enumeration. The four directed edges are separate
entries even when two directions lead to the same period class. The
completeness lemma asks for agreement only where a bound was proved. -/

namespace Arena.Finite

open Slope

variable {b : Field} {p q B : Nat} {v x y : Site} {f : Signed}
  {l m : Template} {k : Int}

def edges (p q : Nat) : List (Site × Site) :=
  (residuesBox p q).flatMap (fun x => [(x,E x),(x,W x),(x,N x),(x,S x)])

theorem mem_edges : (x,y) ∈ edges p q ↔ x ∈ residuesBox p q ∧ Adj x y := by
  simp [edges,Adj]
  grind

theorem on_sites (hp : 0 < p) (hq : 0 < q) (P : Site → Prop)
    (lift : ∀ x i, P x → P (moveBy p q i x)) :
    (∀ x ∈ residuesBox p q, P x) ↔ ∀ x, P x := by
  refine ⟨fun h x => ?_,fun h x _ => h x⟩
  have := lift _ (cell p q x) (h _ (repOf_mem hp hq x))
  rwa [move_rep hp hq x] at this

theorem on_edges (hp : 0 < p) (hq : 0 < q) (P : Site → Site → Prop)
    (lift : ∀ x y i, Adj x y → P x y → P (moveBy p q i x) (moveBy p q i y)) :
    (∀ r ∈ edges p q, P r.1 r.2) ↔ ∀ x y, Adj x y → P x y := by
  constructor
  · intro test x y adj
    let a := repOf p q x
    let i := cell p q x
    have e : moveBy p q i a = x := move_rep hp hq x
    have check (z : Site) (az : Adj a z) := lift a z i az
      (test (a,z) (mem_edges.mpr ⟨repOf_mem hp hq x,az⟩))
    obtain ⟨u,v,w,t⟩ := move_succ p q i a
    rcases adj with rfl|rfl|rfl|rfl
    · rw [← e,u]; exact check _ (.inl rfl)
    · rw [← e,v]; exact check _ (.inr (.inl rfl))
    · rw [← e,w]; exact check _ (.inr (.inr (.inl rfl)))
    · rw [← e,t]; exact check _ (.inr (.inr (.inr rfl)))
  · rintro h ⟨x,y⟩ m
    exact h x y (mem_edges.mp m).2

theorem valid_shift (per : Axial b p q) (hl : TPeriodic p q l) (x i : Site) :
    ValidAt b l (moveBy p q i x) ↔ ValidAt b l x := by
  have bx : b (moveBy p q i x) = b x := per x i.1 i.2
  obtain ⟨e,w,n,s⟩ := move_succ p q i x
  simp only [ValidAt,bx,e,w,n,s,hl _ _ i (.inl rfl),hl _ _ i (.inr (.inl rfl)),
    hl _ _ i (.inr (.inr (.inl rfl))),hl _ _ i (.inr (.inr (.inr rfl)))]

theorem fits_edges (hp : 0 < p) (hq : 0 < q) (hl : TPeriodic p q l)
    (ha : Affine p q v f) (k : Int) :
    (∀ r ∈ edges p q, k*l r.1 r.2 ≤ f r.2 - f r.1) ↔ Fits l k f := by
  refine on_edges hp hq (fun x y => k*l x y ≤ f y - f x) ?_
  intro x y i e h
  rw [hl _ _ _ e,ha,ha]
  omega

def validTest (b : Field) (p q : Nat) (l : Template) : Bool :=
  (residuesBox p q).all fun x => decide ((b x : Int) ≤
    l x (E x) + l x (W x) + l x (N x) + l x (S x) + 3)

theorem validTest_iff (hp : 0 < p) (hq : 0 < q) (per : Axial b p q)
    (hl : TPeriodic p q l) : validTest b p q l = true ↔ Valid b l := by
  simp only [validTest,List.all_eq_true,decide_eq_true_eq]
  exact on_sites hp hq (ValidAt b l) (fun x i => (valid_shift per hl x i).mpr)

def signedAny (p q B : Nat) (test : Signed → Bool) : Bool :=
  (labelTables (2*B) (residuesBox p q)).any (fun a => test (unbias B a))

def Agrees (p q B : Nat) (f g : Signed) : Prop :=
  ∀ x ∈ residuesBox p q, (f x).natAbs ≤ B → g x = f x

theorem signedAny_hits (f : Signed) {test : Signed → Bool}
    (ok : ∀ g, Agrees p q B f g → test g = true) : signedAny p q B test = true := by
  obtain ⟨a,ma,eq⟩ := table_exists (bias B f) (2*B) (residuesBox p q)
  refine List.any_eq_true.mpr ⟨a,ma,ok (unbias B a) ?_⟩
  intro x hx bound
  unfold unbias
  rw [eq x hx]
  unfold bias
  omega

def makeTemplate (p q : Nat) (e w n s : Signed) : Template := fun x y =>
  let z := repOf p q x
  if y = E x then e z else if y = W x then w z else if y = N x then n z else s z

variable {e w n s : Signed}

@[simp] theorem make_e (p q : Nat) (e w n s : Signed) (x : Site) :
    makeTemplate p q e w n s x (E x) = e (repOf p q x) := by simp [makeTemplate]
@[simp] theorem make_w (p q : Nat) (e w n s : Signed) (x : Site) :
    makeTemplate p q e w n s x (W x) = w (repOf p q x) := by
  have ne : W x ≠ E x := by simp [W,E]; omega
  simp [makeTemplate,ne]
@[simp] theorem make_n (p q : Nat) (e w n s : Signed) (x : Site) :
    makeTemplate p q e w n s x (N x) = n (repOf p q x) := by
  have ne : N x ≠ E x := by simp [N,E]; omega
  have nw : N x ≠ W x := by simp [N,W]; omega
  simp [makeTemplate,ne,nw]
@[simp] theorem make_s (p q : Nat) (e w n s : Signed) (x : Site) :
    makeTemplate p q e w n s x (S x) = s (repOf p q x) := by
  have ne : S x ≠ E x := by simp [S,E]; omega
  have nw : S x ≠ W x := by simp [S,W]; omega
  have nn : S x ≠ N x := by simp [S,N]; omega
  simp [makeTemplate,ne,nw,nn]

theorem make_periodic (p q : Nat) (e w n s : Signed) : TPeriodic p q (makeTemplate p q e w n s) := by
  intro x y i adj
  obtain ⟨a,b,c,d⟩ := move_succ p q i x
  rcases adj with rfl|rfl|rfl|rfl <;>
    simp only [← a,← b,← c,← d,make_e,make_w,make_n,make_s,rep_shift]

def templateScan (p q B : Nat) (test : Template → Bool) : Bool :=
  signedAny p q B fun e => signedAny p q B fun w =>
    signedAny p q B fun n => signedAny p q B fun s =>
      test (makeTemplate p q e w n s)

theorem templateScan_sound {test : Template → Bool} (h : templateScan p q B test = true) :
    ∃ l, TPeriodic p q l ∧ test l = true := by
  simp only [templateScan,signedAny,List.any_eq_true] at h
  obtain ⟨e,_,w,_,n,_,s,_,pass⟩ := h
  exact ⟨_,make_periodic _ _ _ _ _ _,pass⟩

def Mimics (B : Nat) (l m : Template) : Prop :=
  ∀ x y, Adj x y → (l x y).natAbs ≤ B → m x y = l x y

theorem templateScan_hits (hp : 0 < p) (hq : 0 < q) (hl : TPeriodic p q l)
    {test : Template → Bool} (ok : ∀ m, TPeriodic p q m → Mimics B l m → test m = true) :
    templateScan p q B test = true := by
  unfold templateScan
  refine signedAny_hits (fun x => l x (E x)) ?_
  intro e he
  refine signedAny_hits (fun x => l x (W x)) ?_
  intro w hw
  refine signedAny_hits (fun x => l x (N x)) ?_
  intro n hn
  refine signedAny_hits (fun x => l x (S x)) ?_
  intro s hs
  refine ok _ (make_periodic p q e w n s) ?_
  intro x y a bound
  let z := repOf p q x
  let i := cell p q x
  have mem := repOf_mem hp hq x
  have eq : moveBy p q i z = x := move_rep hp hq x
  obtain ⟨u,v,t,r⟩ := move_succ p q i z
  have lift (y : Site) (adj : Adj z y) := hl z y i adj
  rcases a with rfl|rfl|rfl|rfl
  · have a := lift _ (.inl rfl)
    rw [← u,eq] at a
    rw [make_e,a]; exact he _ mem (by rw [a] at bound; exact bound)
  · have a := lift _ (.inr (.inl rfl))
    rw [← v,eq] at a
    rw [make_w,a]; exact hw _ mem (by rw [a] at bound; exact bound)
  · have a := lift _ (.inr (.inr (.inl rfl)))
    rw [← t,eq] at a
    rw [make_n,a]; exact hn _ mem (by rw [a] at bound; exact bound)
  · have a := lift _ (.inr (.inr (.inr rfl)))
    rw [← r,eq] at a
    rw [make_s,a]; exact hs _ mem (by rw [a] at bound; exact bound)

def SameEdges (l m : Template) : Prop := ∀ x y, Adj x y → m x y = l x y

theorem SameEdges.fits (h : SameEdges l m) (fit : Fits l k f) : Fits m k f := by
  intro x y e
  rw [h _ _ e]
  exact fit x y e

theorem SameEdges.valid (h : SameEdges l m) (valid : Valid b l) : Valid b m := by
  intro x
  unfold ValidAt
  rw [h _ _ (.inl rfl),h _ _ (.inr (.inl rfl)),h _ _ (.inr (.inr (.inl rfl))),
    h _ _ (.inr (.inr (.inr rfl)))]
  exact valid x

theorem SameEdges.member (h : SameEdges l m) (mem : Member p q l v k) : Member p q m v k := by
  obtain ⟨f,ha,hf⟩ := mem
  exact ⟨f,ha,h.fits hf⟩

theorem templateScan_full {D : Nat} (hp : 0 < p) (hq : 0 < q) (hk : 0 < k)
    (ha : Affine p q v f) (hv : (radius v : Int) ≤ k*D) (hl : TPeriodic p q l)
    (valid : Valid b l) (fit : Fits l k f) {test : Template → Bool}
    (ok : ∀ m, TPeriodic p q m → SameEdges l m → test m = true) :
    templateScan p q (Scaled.limit p q D) test = true := by
  refine templateScan_hits hp hq hl (fun m per same => ok m per ?_)
  intro x y e
  exact same x y e (Scaled.symbol_bound hp hq hk ha (Scaled.defect fit valid hk) hv fit (valid x) e)

end Arena.Finite
