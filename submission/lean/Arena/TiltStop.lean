import Arena.TiltRise

/-! A local test for stopping at an attained rate. The zero endpoint
does not require a perturbation towards negative rates. -/
namespace Arena.Slope

def EndRate (b : Field) (p q : Nat) (t : Site) (n k : Int) : Prop :=
  0 ≤ n ∧ 0 < k ∧ Attain b p q t n k ∧ ¬Pass b p q t n k

def TopRate (b : Field) (p q : Nat) (t : Site) (n k : Int) : Prop :=
  0 ≤ n ∧ 0 < k ∧ Attain b p q t n k ∧
  ∀ a c, 0 < c → Attain b p q t a c → a*k ≤ n*c

variable {b : Field} {G F : Signed} {p q D : Nat} {t s : Site} {n k a c : Int}

theorem flat_round (hp : 0 < p) (hq : 0 < q)
    (af : Affine p q (times 0 (normal t)) F) (_hk : 0 < k)
    (gf : Good b (fun x => F x/k)) : Band b p q t (fun x => F x/k) := by
  rw [times_zero] at af
  apply band_flat hp hq t _ gf
  intro x i; dsimp only; rw [af,dot_symm O,dot_zero]; simp

theorem Room.backward (r : Room b p q t F n k (-1))
    (hb : Stable b) (hp : 0 < p) (hq : 0 < q) (hk : 0 < k) (hn : 0 ≤ n)
    (atn : Attain b p q t n k) (af : Affine p q (times n (normal t)) F) :
    Band b p q t (fun x => F x/k) := by
  obtain ⟨l,a,c,_,vl,lf,hc,ha,gap,g,ag,lg⟩ := r
  have sm : a*k < n*c := by omega
  have bg := atn.before hb hp hq ag lg vl hc hk ha sm
  exact bg.propagate_floor hp hq ag af lg lf vl hc hk hn sm

theorem Room.forward (r : Room b p q t F n k 1)
    (hp : 0 < p) (hq : 0 < q) (hk : 0 < k)
    (af : Affine p q (times n (normal t)) F) (bf : Band b p q t (fun x => F x/k)) :
    ∃ a c l, TPeriodic p q l ∧ Valid b l ∧ 0 < c ∧ 0 ≤ a ∧ n*c < a*k ∧
      Member p q l (times n (normal t)) k ∧ Member p q l (times a (normal t)) c ∧
      Attain b p q t a c := by
  obtain ⟨l,a,c,pl,vl,lf,hc,ha,gap,g,ag,lg⟩ := r
  have sm : n*c < a*k := by omega
  have bg := bf.propagate_floor hp hq af ag lf lg vl hk hc ha sm
  exact ⟨a,c,l,pl,vl,hc,ha,sm,⟨F,af,lf⟩,⟨g,ag,lg⟩,_,bg,(ag.rate hp hq).floor hc⟩

theorem Pass.improve (pass : Pass b p q t n k)
    (hb : Stable b) (hp : 0 < p) (hq : 0 < q) (hk : 0 < k) (hn : 0 ≤ n)
    (atn : Attain b p q t n k) :
    ∃ a c l, TPeriodic p q l ∧ Valid b l ∧ 0 < c ∧ 0 ≤ a ∧ n*c < a*k ∧
      Member p q l (times n (normal t)) k ∧ Member p q l (times a (normal t)) c ∧
      Attain b p q t a c := by
  obtain ⟨F,af,up,down⟩ := pass
  apply up.forward hp hq hk af
  rcases down with rfl|r
  · obtain ⟨l,_,_,_,vl,lf,_⟩ := up
    exact flat_round hp hq af hk (lf.good_floor hk vl)
  · exact r.backward hb hp hq hk hn atn af

theorem TopRate.stop (top : TopRate b p q t n k)
    (hb : Stable b) (hp : 0 < p) (hq : 0 < q) : EndRate b p q t n k := by
  obtain ⟨hn,hk,atn,bound⟩ := top
  refine ⟨hn,hk,atn,fun pass => ?_⟩
  obtain ⟨a,c,_,_,_,hc,_,sm,_,_,at'⟩ := pass.improve hb hp hq hk hn atn
  exact Int.not_le_of_gt sm (bound a c hc at')

theorem EndRate.bound (top : EndRate b p q t n k) (fr : Frame p q t s)
    (per : Axial b p q) (D : Nat) : RiseBound b p q t s D n k :=
  fr.rise per top.1 top.2.1 D top.2.2.2

theorem RiseBound.band (r : RiseBound b p q t s D n k) (grad : GradientBound b D) :
    ∃ B : Nat, ∀ G, Band b p q t G → ∀ x j, 0 ≤ j →
      k*(G (scroll p q s x j) - G x) ≤ n*j+B := by
  obtain ⟨B,hB⟩ := r
  refine ⟨B,fun G bg x j hj => ?_⟩
  obtain ⟨h,hh,ch,eq⟩ := bg ((level p q t x).natAbs +
    (level p q t (scroll p q s x j)).natAbs)
  have := hB h hh ch (hh.local.slope grad) x j hj
  rw [eq _ (by omega),eq _ (by omega)] at this
  exact this

theorem RiseBound.top (rise : RiseBound b p q t s D n k) (grad : GradientBound b D)
    (fr : Frame p q t s) (hk : 0 < k) (hc : 0 < c) (atc : Attain b p q t a c) :
    a*k ≤ n*c := by
  obtain ⟨B,hB⟩ := rise.band grad
  obtain ⟨f,bf,C,hC⟩ := atc
  apply Int.le_of_not_gt; intro bad
  let j := c*B + k*(2*C) + 1
  have jpos : 0 < j := by
    have := Int.mul_nonneg (Int.le_of_lt hc) (show (0:Int) ≤ B by omega)
    have := Int.mul_nonneg (Int.le_of_lt hk) (show (0:Int) ≤ 2*(C:Int) by omega)
    dsimp only [j]; omega
  have prom := hB f bf O j (Int.le_of_lt jpos)
  have up := Int.mul_le_mul_of_nonneg_left prom (Int.le_of_lt hc)
  let x := scroll p q s O j
  have v0 := hC O
  have v1 := hC (scroll p q s O j)
  dsimp only at v0 v1
  rw [fr.level_scroll,Int.mul_add] at v1
  have low : a*j-2*C ≤ c*(f x - f O) := by
    rw [Int.mul_sub]; dsimp only [x]; omega
  have lo := Int.mul_le_mul_of_nonneg_left low (Int.le_of_lt hk)
  have big := Int.mul_le_mul_of_nonneg_right (show n*c + 1 ≤ a*k by omega) (Int.le_of_lt jpos)
  have same : c*(k*(f x-f O)) = k*(c*(f x-f O)) := by grind
  have mid : c*(k*(f x-f O)) ≤ c*(n*j+B) := up
  rw [same] at mid
  have final := Int.le_trans lo mid
  have end1 : k*(a*j-2*C) = a*k*j - k*(2*C) := by grind
  have end2 : c*(n*j+B) = n*c*j + c*B := by grind
  rw [end1,end2] at final
  rw [Int.add_mul,Int.one_mul] at big
  have jeq : j = c*B + k*(2*C) + 1 := rfl
  omega

theorem EndRate.top (top : EndRate b p q t n k) (fr : Frame p q t s)
    (per : Axial b p q) (grad : GradientBound b D) : TopRate b p q t n k :=
  ⟨top.1,top.2.1,top.2.2.1,fun _ _ hc atc =>
    (top.bound fr per D).top grad fr top.2.1 hc atc⟩

end Arena.Slope
