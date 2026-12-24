import Arena.TiltGap

/-! Any cell meeting the strict interior of the linked increments is
fully included. A separate weaker statement is available for functions
satisfying only a one-sided estimate, including partial gluing. -/
namespace Arena.Slope

variable {b : Field} {p q D r : Nat} {s t x y v w a : Site}
  {F H d g : Signed} {l : Template} {k c : Int}

theorem cell_growth (hp : 0 < p) (hq : 0 < q) (x : Site) (r : Nat)
    (hx : p+q+(p+q)*r < radius x) : r < radius (cell p q x) := by
  apply Nat.lt_of_not_ge; intro hr
  let i := cell p q x
  have sm : radius (lattice p q i) ≤ (p+q)*r := by
    have low : i.1.natAbs + i.2.natAbs ≤ r := hr
    simp only [radius,lattice,Int.natAbs_mul,Int.natAbs_natCast,Nat.add_mul]
    rw [Nat.mul_comm p,Nat.mul_comm q]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ (by omega))
  apply Nat.not_le_of_gt hx
  have bd := radius_add (repOf p q x) (lattice p q i)
  rw [show shift (repOf p q x) (lattice p q i) = x from split_site hp hq x] at bd
  exact Nat.le_trans bd (Nat.add_le_add (rep_radius hp hq x) sm)

theorem Inner.grow (h : Inner b p q v k) (u : Setting b p q D d)
    (hk : 0 < k) (bd : ∃ B : Int, ∀ x, k*g x ≤ dot v (cell p q x) + B) (A : Int) :
    ∃ B : Nat, ∀ x, B < radius x → g x + A ≤ d x := by
  obtain ⟨B,hB⟩ := bd
  let T := k*(D*(p+q):Nat)
  let C := (B+k*A+T).natAbs
  obtain ⟨R,hR⟩ := h.margin u hk C
  refine ⟨p+q+(p+q)*R,fun x hx => ?_⟩
  have le := hR _ (cell_growth u.hp u.hq x R hx)
  have he := Int.mul_le_mul_of_nonneg_left (u.drift x) (Int.le_of_lt hk)
  rw [Int.mul_add] at he
  have good : B+k*A+k*(D*(p+q):Nat) ≤ C := by dsimp only [C,T]; omega
  have := hB x
  apply Int.le_of_mul_le_mul_left _ hk
  rw [Int.mul_add]; omega

theorem Inner.realize (h : Inner b p q v k) (u : Setting b p q D d)
    (hk : 0 < k) (gg : Good b g)
    (bd : ∃ B : Int, ∀ x, k*g x ≤ dot v (cell p q x) + B) : Local b g :=
  u.cap.local.engulf gg (h.grow u hk bd)

theorem Near.upper (h : Near F k H) (A : Int) : ∃ B : Int, ∀ x, k*(F x+A) ≤ H x+B := by
  obtain ⟨B,hB⟩ := h.plus A
  exact ⟨B,fun x => by have h := hB x; dsimp only at h; omega⟩

theorem Inner.transfer (h : Inner b p q v k) (u : Setting b p q D d)
    (hk : 0 < k) (af : Affine p q v F) (lf : Fits l k F) (vl : Valid b l)
    (lg : Fits l 1 g) : Local b g := by
  intro r
  let f := fun x => F x/k
  obtain ⟨B,hB⟩ := finite_signed_bound (fun x => g x - f x) r
  obtain ⟨T,hT⟩ := ((af.near u.hp u.hq).floor hk).upper B
  have loc : Local b (fun x => min (g x) (f x + B)) := by
    apply h.realize u hk ((lg.min ((lf.floor hk).plus B)).good vl)
    refine ⟨T,fun x => ?_⟩
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_left (Int.min_le_right ..) (Int.le_of_lt hk)) (hT x)
  obtain ⟨G,hG,e⟩ := loc r
  refine ⟨G,hG,fun x hx => ?_⟩
  have := hB x (by unfold Box; unfold radius at hx; omega)
  rw [e x hx]; dsimp only; omega

theorem Inner.include (h : Inner b p q v k) (u : Setting b p q D d)
    (hk : 0 < k) (pl : TPeriodic p q l) (vl : Valid b l)
    (mem : Member p q l v k) (out : IntegerCell p q l w) : Linked b p q w := by
  apply h.anchor.push hk pl vl mem out
  obtain ⟨g,ag,lg⟩ := out
  obtain ⟨F,af,lf⟩ := mem
  exact ⟨g,ag,h.transfer u hk af lf vl lg⟩

theorem Inner.cell_support (h : Inner b p q v k) (u : Setting b p q D d)
    (hk : 0 < k) (pl : TPeriodic p q l) (vl : Valid b l) (mem : Member p q l v k)
    (hc : 0 < c) (ma : Member p q l a c) : Anchor b p q a c := by
  intro i
  obtain ⟨w,mw,ge⟩ := ma.integer_ge u.hp u.hq pl hc i
  exact ⟨w,h.include u hk pl vl mem mw,ge⟩

theorem flat_access (hp : 0 < p) (hq : 0 < q) (vl : Valid b l)
    (mem : IntegerCell p q l O) (out : IntegerCell p q l w) : Accessible b p q w := by
  obtain ⟨g,ag,lg⟩ := out
  obtain ⟨f,af,lf⟩ := mem
  obtain ⟨B,hB⟩ := finite_signed_bound f (p+q)
  have upper (x : Site) : f x ≤ B := by
    have h := hB (repOf p q x) (by have := rep_radius hp hq x; unfold Box; unfold radius at this; omega)
    rw [af.expand hp hq x,dot_symm,dot_zero]; omega
  refine ⟨g,ag,fun r => ?_⟩
  obtain ⟨A,hA⟩ := finite_signed_bound (fun x => g x-f x) r
  refine ⟨_,⟨(lg.min (lf.plus A)).good vl,(B:Int)+A,fun x => ?_⟩,fun x hx => ?_⟩
  · have := upper x; dsimp only; omega
  · have := hA x (by unfold Box; unfold radius at hx; omega)
    omega

theorem flat_link (hp : 0 < p) (hq : 0 < q) (pl : TPeriodic p q l) (vl : Valid b l)
    (mem : IntegerCell p q l O) (out : IntegerCell p q l w) : Linked b p q w :=
  Linked.start.anchor.push (by decide) pl vl mem out (flat_access hp hq vl mem out)

end Arena.Slope
