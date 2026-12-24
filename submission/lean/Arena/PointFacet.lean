import Arena.PointWing
import Arena.PointPrimitive

/-!
Geometric data in period index coordinates. The list may include
redundant points, repeated entries and points in the interior of a face.
-/
namespace Arena.Point

open Arena.Slope

def MaxAt (V : List Site) (v t : Site) : Prop :=
  v ∈ V ∧ ∀ w ∈ V, dot w t ≤ dot v t

def InHull (V : List Site) (u : Site) (k : Int) : Prop :=
  ∀ t, ∃ w ∈ V, dot u t ≤ k * dot w t

def Rim (f : Face) (hi : Bool) (v : Site) : Prop :=
  dot v f.t = f.m ∧ dot v f.s = EndRate f hi

structure Facet (V : List Site) (f : Face) : Prop where
  top : ∀ v ∈ V, dot v f.t ≤ f.m
  range : ∀ v ∈ V, dot v f.t = f.m → f.lo ≤ dot v f.s ∧ dot v f.s ≤ f.hi
  ends : ∀ hi, ∃ v ∈ V, Rim f hi v

def OnGrid (p q : Nat) (f : Face) : Prop := f.p = p ∧ f.q = q

def Short (R : Nat) (f : Face) : Prop :=
  radius f.t ≤ 2*R ∧ radius f.s ≤ radius f.t + 1

def HasPlane (V : List Site) : Prop :=
  O ∈ V ∧ ∃ a ∈ V, ∃ d ∈ V, determinant a d ≠ 0

def BoundedList (V : List Site) (R : Nat) : Prop := ∀ v ∈ V, radius v ≤ R

def orient (hi : Bool) : Int := if hi then 1 else -1

variable {V : List Site} {f g : Face} {p q R : Nat} {hi : Bool}
    {x y u v w t s : Site} {k : Int}

theorem det_flip (t s : Site) : determinant s t = -determinant t s := by
  simp only [determinant,Int.mul_comm]
  omega

theorem det_eval (t s v x : Site) : determinant t s * dot v x =
    determinant x s * dot v t + determinant t x * dot v s := by
  simp only [determinant,dot]
  grind

theorem det_expand (det : determinant t s = 1) (v x : Site) :
    dot v x = determinant x s * dot v t + determinant t x * dot v s := by
  have e := det_eval t s v x
  rwa [det,Int.one_mul] at e

theorem dot_pair_injective (det : determinant t s ≠ 0) (a : dot v t = dot w t)
    (d : dot v s = dot w s) : v = w := by
  have eq (x : Site) : dot v x = dot w x := by
    apply Int.eq_of_mul_eq_mul_left det
    rw [det_eval t s v,det_eval t s w,a,d]
  apply Prod.ext
  · simpa [dot] using eq (1,0)
  · simpa [dot] using eq (0,1)

theorem normal_decomp (det : determinant t s = 1) (a : dot v t = 0) :
    v = times (dot v s) (Slope.normal t) := by
  apply dot_pair_injective (t:=t) (s:=s) (by omega)
  · rw [dot_left,a,normal_orthogonal,Int.mul_zero]
  · rw [dot_left,normal_dot,det,Int.mul_one]

theorem Rim.unique (h : Rim f hi v) (d : Rim f hi w) : v = w :=
  dot_pair_injective (t:=f.t) (s:=f.s) (by have := f.orientation; omega)
    (h.1.trans d.1.symm) (h.2.trans d.2.symm)

theorem Facet.maximal (h : Facet V f) (hv : v ∈ V) (r : Rim f hi v) : MaxAt V v f.t :=
  ⟨hv,fun w hw => by rw [r.1]; exact h.top _ hw⟩

theorem Facet.gap (h : Facet V f) (r : Rim f hi v) (hw : w ∈ V)
    (eq : dot w f.t = dot v f.t) : 0 ≤ orient hi * (dot v f.s - dot w f.s) := by
  have span := h.range _ hw (eq.trans r.1)
  rw [r.2]
  cases hi <;> simp [orient,EndRate] <;> omega

theorem Facet.difference (_h : Facet V f) (lower : Rim f false x) (upper : Rim f true y) :
    vec x y = times (f.hi-f.lo) (Slope.normal f.t) := by
  have a : dot (vec x y) f.t = 0 := by
    rw [dot_symm,dot_vec,dot_symm _ y,dot_symm _ x,lower.1,upper.1,Int.sub_self]
  have d : dot (vec x y) f.s = f.hi-f.lo := by
    rw [dot_symm,dot_vec,dot_symm _ y,dot_symm _ x,lower.2,upper.2]
    rfl
  rw [normal_decomp f.orientation a,d]

theorem Facet.t_bound (h : Facet V f) (bound : BoundedList V R) : radius f.t ≤ 2*R := by
  obtain ⟨x,hx,l⟩ := h.ends false
  obtain ⟨y,hy,r⟩ := h.ends true
  have low := scale_lower (show 0 < f.hi-f.lo by have := f.proper; omega) (Slope.normal f.t)
  rw [normal_size,← h.difference l r] at low
  have := vec_rad x y
  have := bound x hx
  have := bound y hy
  omega

theorem Facet.sizes (h : Facet V f) (bound : BoundedList V R) (short : Short R f) :
    f.m.natAbs ≤ R*(2*R) ∧ f.lo.natAbs ≤ R*(2*R+1) ∧ f.hi.natAbs ≤ R*(2*R+1) := by
  obtain ⟨x,hx,l⟩ := h.ends false
  obtain ⟨y,hy,r⟩ := h.ends true
  have a := Nat.le_trans (dot_bound x f.t short.1) (Nat.mul_le_mul_right _ (bound _ hx))
  have hs : radius f.s ≤ 2*R+1 := by unfold Short at short; omega
  have d := Nat.le_trans (dot_bound x f.s hs) (Nat.mul_le_mul_right _ (bound _ hx))
  have e := Nat.le_trans (dot_bound y f.s hs) (Nat.mul_le_mul_right _ (bound _ hy))
  rw [l.1] at a
  rw [l.2] at d
  rw [r.2] at e
  exact ⟨a,d,e⟩

theorem Facet.interval (h : Facet V f) (hk : 0 < k)
    (inside : InHull V u k) (touch : dot u f.t = k*f.m) :
    k*f.lo ≤ dot u f.s ∧ dot u f.s ≤ k*f.hi := by
  obtain ⟨B,hB⟩ := bound_list (fun v => (dot v f.s).natAbs) V
  let L : Int := (B:Int)+f.lo.natAbs+f.hi.natAbs
  have bound (z : Int) (choice : z = 1 ∨ z = -1) (x : Site) (hx : x ∈ V) :
      L*dot x f.t + z*dot x f.s ≤ L*f.m + (if z = 1 then f.hi else -f.lo) := by
    have le := h.top _ hx
    by_cases tied : dot x f.t = f.m
    · have range := h.range _ hx tied
      rw [tied]
      rcases choice with rfl|rfl <;> simp <;> omega
    · have e := Int.mul_le_mul_of_nonneg_left (show dot x f.t + 1 ≤ f.m by omega)
        (show 0 ≤ L by unfold L; omega)
      rw [Int.mul_add,Int.mul_one] at e
      have := hB _ hx
      rcases choice with rfl|rfl <;> simp <;> unfold L at * <;> omega
  have both (z : Int) (choice : z = 1 ∨ z = -1) :
      z*dot u f.s ≤ k*(if z = 1 then f.hi else -f.lo) := by
    obtain ⟨x,hx,cmp⟩ := inside (shift (times L f.t) (times z f.s))
    rw [dot_shift,dot_shift,dot_times,dot_times,dot_times,dot_times,touch] at cmp
    have := Int.le_trans cmp (Int.mul_le_mul_of_nonneg_left (bound z choice x hx) (Int.le_of_lt hk))
    rw [Int.mul_add k,← Int.mul_assoc,Int.mul_comm L k,Int.mul_assoc] at this
    omega
  have := both 1 (.inl rfl)
  have := both (-1) (.inr rfl)
  simp [Int.mul_neg] at *
  omega

theorem Facet.strict (h : Facet V f) (hk : 0 < k)
    (inside : InHull V u k) (touch : dot u f.t = k*f.m)
    (notEnd : ∀ hi v, v ∈ V → Rim f hi v → u ≠ times k v) :
    k*f.lo < dot u f.s ∧ dot u f.s < k*f.hi := by
  have no (hi : Bool) : dot u f.s ≠ k * EndRate f hi := by
    obtain ⟨v,hv,r⟩ := h.ends hi
    intro e
    apply notEnd hi v hv r
    apply dot_pair_injective (t:=f.t) (s:=f.s) (by have := f.orientation; omega)
    · rw [dot_left,r.1,touch]
    · rw [dot_left,r.2,e]
  have l : dot u f.s ≠ k*f.lo := no false
  have r : dot u f.s ≠ k*f.hi := no true
  have := h.interval hk inside touch
  omega

end Arena.Point
