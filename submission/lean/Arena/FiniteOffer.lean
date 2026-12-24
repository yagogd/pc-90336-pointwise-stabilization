import Arena.FiniteCompression
import Arena.TiltAffine
import Arena.PointOffers

/-! A bounded test for the *same* primary support and heights in both
orientations of a reverse offer. The two secondary labels may differ.
All arithmetic comparisons are on exact integers. -/

namespace Arena.Finite

open Arena.Point

variable {b : Field} {p q : Nat} {X Y x y : Site} {I : Site → Prop}
  {H L : Signed} {i h l : Field}

def signed (f : Field) : Signed := fun x => (f x:Int)

def blocked (p q : Nat) (X Y : Site) (i h l : Field) (x : Site) : Field := fun y =>
  let u := repOf p q x
  let v := repOf p q y
  let a := (h u : Int) + (projection Y y - projection Y x)
  let d := (l u : Int) + (projection X y - projection X x)
  if i v = 1 ∧ a ≤ h v ∧ (a = h v → (l v:Int) ≤ d) then 0 else 1

def side (b : Field) (p q : Nat) (X Y : Site) (i h l : Field) : Bool :=
  (residuesBox p q).all fun x => decide
    (i (repOf p q x) = 1 → b x + incoming (blocked p q X Y i h l x) x ≤ 3)

def sideTest (b : Field) (p q : Nat) (X Y : Site) (i h : Field) : Bool :=
  (labelTables (budget (residuesBox p q) (radius X)) (residuesBox p q)).any
    (side b p q X Y i h)

def offerTest (b : Field) (p q : Nat) (X Y : Site) (dual : Bool) : Bool :=
  let s := residuesBox p q
  (labelTables 1 s).any fun i =>
    (s.any fun x => decide (i (repOf p q x) = 1)) &&
    (labelTables (budget s (radius Y)) s).any fun h =>
      sideTest b p q X Y i h && (!dual || sideTest b p q (neg X) Y i h)

private theorem full_blocked (p q : Nat) (X Y : Site) (i h l : Field) (x : Site) :
    off (Allowed p q X Y (fun z => i z = 1) (signed h) (signed l) x) =
      blocked p q X Y i h l x := by
  funext y
  unfold off
  split
  · rename_i e
    unfold blocked
    exact (ite_eq_left e).symm
  · rename_i e
    unfold blocked
    exact (ite_eq_right e).symm

private theorem shifted_blocked (p q : Nat) (X Y : Site) (i h l : Field) (x k : Site) :
    incoming (blocked p q X Y i h l (moveBy p q k x)) (moveBy p q k x) =
      incoming (blocked p q X Y i h l x) x := by
  have eq (z : Site) :
      blocked p q X Y i h l (moveBy p q k x) (moveBy p q k z) = blocked p q X Y i h l x z := by
    simp only [blocked,rep_move,projection_move,Int.add_sub_add_right]
  obtain ⟨e,w,n,s⟩ := Slope.move_succ p q k x
  simp only [incoming,e,w,n,s,eq]

theorem side_iff (per : Axial b p q) (hp : 0 < p) (hq : 0 < q)
    (X Y : Site) (i h l : Field) :
    side b p q X Y i h l = true ↔
      ∀ x, i (repOf p q x) = 1 →
        Quota b (Allowed p q X Y (fun z => i z = 1) (signed h) (signed l) x) x := by
  simp only [side,List.all_eq_true,decide_eq_true_eq,Quota,full_blocked]
  constructor
  · intro test x hx
    let a := repOf p q x
    let k := Slope.cell p q x
    have eq : moveBy p q k a = x := Slope.move_rep hp hq x
    have qx := test a (repOf_mem hp hq x) (by rwa [← rep_move p q k a,eq])
    have bx : b x = b a := eq ▸ (show b (moveBy p q k a) = b a from per a k.1 k.2)
    rw [bx,← eq,shifted_blocked]
    exact qx
  · exact fun h x _ => h x

private theorem compact_table (s : List Site) (w : Nat) (H : Signed) :
    ∃ h ∈ labelTables (budget s w) s, Compares s w H h := by
  obtain ⟨f,sml,cmp⟩ := compress s w H
  obtain ⟨h,hh,eq⟩ := table_exists f (budget s w) s
  refine ⟨h,hh,?_⟩
  intro x hx y hy d hd
  rw [eq x hx,eq y hy,Nat.min_eq_left (sml x hx),Nat.min_eq_left (sml y hy)]
  exact cmp x hx y hy d hd

private theorem marks (s : List Site) (I : Site → Prop) :
    ∃ i ∈ labelTables 1 s, ∀ x ∈ s, I x ↔ i x = 1 := by
  classical
  obtain ⟨i,hi,e⟩ := table_exists (fun x => if I x then 1 else 0) 1 s
  refine ⟨i,hi,?_⟩
  intro x hx
  by_cases inI : I x <;> simp [e x hx,inI]

private theorem diff (Y : Site) (e : Adj x y) :
    (projection Y y - projection Y x).natAbs ≤ radius Y := by
  have := projection_step Y e
  have := projection_step Y e.symm
  omega

private theorem compact_allowed (hp : 0 < p) (hq : 0 < q)
    (sel : ∀ z ∈ residuesBox p q, I z ↔ i z = 1)
    (ch : Compares (residuesBox p q) (radius Y) H h)
    (cl : Compares (residuesBox p q) (radius X) L l)
    (e : Adj x y) :
    Allowed p q X Y I H L x y ↔
      Allowed p q X Y (fun z => i z = 1) (signed h) (signed l) x y := by
  have sx := repOf_mem hp hq x
  have sy := repOf_mem hp hq y
  have hh := ch _ sx _ sy _ (diff Y e)
  have he := ch.eq_iff sx sy (diff Y e)
  have hl := cl _ sy _ sx _ (diff X e.symm)
  simp only [Allowed,signed,sel _ sy,hh,he]
  omega

private theorem refl_compares (s : List Site) (w : Nat) (f : Field) :
    Compares s w (signed f) f := fun _ _ _ _ _ _ => Iff.rfl

theorem sideTest_iff (per : Axial b p q) (hp : 0 < p) (hq : 0 < q) (X : Site)
    (sel : ∀ z ∈ residuesBox p q, I z ↔ i z = 1)
    (ch : Compares (residuesBox p q) (radius Y) H h) :
    sideTest b p q X Y i h = true ↔ SideOffer b p q X Y I H := by
  rw [sideTest,List.any_eq_true]
  constructor
  · rintro ⟨l,_,hl⟩
    refine ⟨signed l,?_⟩
    intro x hx
    have hit := (sel _ (repOf_mem hp hq x)).mp hx
    have quota := (side_iff per hp hq _ _ _ _ _).mp hl x hit
    exact quota.mono (fun _ e => (compact_allowed hp hq sel ch
        (refl_compares _ (radius X) l) e).mpr)
  · rintro ⟨L,hl⟩
    obtain ⟨l,mem,cl⟩ := compact_table (residuesBox p q) (radius X) L
    refine ⟨l,mem,(side_iff per hp hq _ _ _ _ _).mpr ?_⟩
    intro x hx
    have hit := (sel _ (repOf_mem hp hq x)).mpr hx
    exact (hl x hit).mono (fun _ e => (compact_allowed hp hq sel ch cl e).mp)

private theorem dual_iff (a d : Bool) : (!d || a) = true ↔ (d = true → a = true) := by
  cases a <;> cases d <;> decide

theorem offerTest_iff (per : Axial b p q) (hp : 0 < p) (hq : 0 < q)
    (X Y : Site) (dual : Bool) :
    offerTest b p q X Y dual = true ↔ ReverseOffer b p q X Y dual := by
  simp only [offerTest,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,dual_iff]
  constructor
  · rintro ⟨i,_,⟨x,_,e⟩,h,_,hs,hd⟩
    let J := fun z => i z = 1
    have sel : ∀ z ∈ residuesBox p q, J z ↔ i z = 1 := fun _ _ => Iff.rfl
    have ch := refl_compares (residuesBox p q) (radius Y) h
    exact ⟨J,signed h,⟨x,e⟩,(sideTest_iff per hp hq X sel ch).mp hs,
      fun d => (sideTest_iff per hp hq (neg X) sel ch).mp (hd d)⟩
  · rintro ⟨J,H,⟨x,e⟩,hs,hd⟩
    obtain ⟨i,hi,sel⟩ := marks (residuesBox p q) J
    obtain ⟨h,hh,ch⟩ := compact_table (residuesBox p q) (radius Y) H
    have er := rep_move p q (Slope.cell p q x) (repOf p q x)
    rw [Slope.move_rep hp hq x] at er
    refine ⟨i,hi,⟨repOf p q x,repOf_mem hp hq x,?_⟩,h,hh,
      (sideTest_iff per hp hq X sel ch).mpr hs,
      fun d => (sideTest_iff per hp hq (neg X) sel ch).mpr (hd d)⟩
    rw [← er]
    exact (sel _ (repOf_mem hp hq x)).mp e

end Arena.Finite
