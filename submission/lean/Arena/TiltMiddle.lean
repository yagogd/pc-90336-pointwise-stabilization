import Arena.TiltJoin

/-! Any admissible periodic field at a strictly intermediate rate is
attainable on bands. Hence a shared template at a positive extremal rate
can be used twice, once from below and then once at that rate. -/
namespace Arena.Slope

def Attain (b : Field) (p q : Nat) (t : Site) (n k : Int) : Prop :=
  ∃ f, Band b p q t f ∧ Rate p q t f n k

variable {b : Field} {f g h w : Signed} {p q : Nat} {t v s x y : Site}
  {l l' : Template} {n m k d a c : Int}

theorem attain_zero (hb : Stable b) (p q : Nat) (t : Site) (k : Int) :
    Attain b p q t 0 k := ⟨_,band_constant hb p q t 0,0,fun _ => by simp⟩

theorem Rate.inward (rf : Rate p q t f n k) (rg : Rate p q t g m d)
    (rw : Rate p q t w a c) (hk : 0 < k) (hd : 0 < d) (hc : 0 < c)
    (lo : n*c < a*k) (hi : a*d < m*c) (A : Int) :
    ∃ L : Nat, ∀ x, L ≤ (level p q t x).natAbs → w x + A ≤ max (f x) (g x) := by
  obtain ⟨B,_,hB⟩ := rf.separate (rw.plus A) hk hc lo
  obtain ⟨C,hC,_⟩ := (rw.plus A).separate rg hc hd hi
  refine ⟨B.natAbs+C.natAbs,fun x hx => ?_⟩
  by_cases e : C ≤ level p q t x
  · exact Int.le_trans (hC x e) (Int.le_max_right ..)
  · exact Int.le_trans (hB x (by omega)) (Int.le_max_left ..)

theorem Attain.middle (lf : Attain b p q t n k) (uf : Attain b p q t m d)
    (hp : 0 < p) (hq : 0 < q) (gw : Good b w) (cw : Cyl (lattice p q t) w)
    (rw : Rate p q t w a c) (hk : 0 < k) (hd : 0 < d) (hc : 0 < c)
    (lo : n*c < a*k) (hi : a*d < m*c) : Band b p q t w := by
  obtain ⟨f,bf,rf⟩ := lf
  obtain ⟨g,bg,rg⟩ := uf
  have up (r : Nat) : ∃ B : Int, ∀ x, (level p q t x).natAbs ≤ r → w x ≤ B := by
    obtain ⟨B,hB⟩ := rw.bounded hc r
    exact ⟨B,fun x hx => by have := hB x hx; omega⟩
  have inn (r : Nat) : ∃ A : Int, ∀ x, (level p q t x).natAbs ≤ r →
      max (f x) (g x) - w x ≤ A := by
    obtain ⟨B,hB⟩ := rf.bounded hk r
    obtain ⟨C,hC⟩ := rg.bounded hd r
    obtain ⟨K,hK⟩ := rw.bounded hc r
    refine ⟨B+C+K,fun x hx => ?_⟩
    have := hB x hx; have := hC x hx; have := hK x hx; omega
  intro r
  obtain ⟨h,hh,ch,eq⟩ := (bf.join bg).engulf_window hp hq gw up inn
    (rf.inward rg rw hk hd hc lo hi) r
  exact ⟨h,hh,ch cw,eq⟩

theorem Attain.below_middle (lf : Attain b p q t n k) (uf : Attain b p q t m d)
    (hp : 0 < p) (hq : 0 < q) (gh : Good b h)
    (rw : Rate p q t w a c) (hk : 0 < k) (hd : 0 < d) (hc : 0 < c)
    (lo : n*c < a*k) (hi : a*d < m*c) (le : ∀ x, h x ≤ w x) : Local b h := by
  obtain ⟨f,bf,rf⟩ := lf
  obtain ⟨g,bg,rg⟩ := uf
  apply (bf.join bg).engulf_local hp hq gh
  · intro r
    obtain ⟨B,hB⟩ := rw.bounded hc r
    refine ⟨B,fun x hx => ?_⟩
    have := le x; have := hB x hx; omega
  · intro A
    obtain ⟨L,hL⟩ := rf.inward rg rw hk hd hc lo hi A
    refine ⟨L,fun x hx => ?_⟩
    exact Int.le_trans (Int.add_le_add_right (le x) A) (hL x hx)

theorem Attain.to_local (lf : Attain b p q t n k) (uf : Attain b p q t m d)
    (hp : 0 < p) (hq : 0 < q) (rw : Rate p q t w a c)
    (hk : 0 < k) (hd : 0 < d) (hc : 0 < c)
    (lo : n*c < a*k) (hi : a*d < m*c) (lw : Fits l 1 w) (lh : Fits l 1 h)
    (vl : Valid b l) : Local b h := by
  intro r
  obtain ⟨B,hB⟩ := finite_signed_bound (fun x => h x-w x) r
  have loc := lf.below_middle uf hp hq ((lh.min (lw.plus B)).good vl) (rw.plus B)
    hk hd hc lo hi (fun _ => Int.min_le_right ..)
  obtain ⟨f,hf,eq⟩ := loc r
  refine ⟨f,hf,fun x hx => ?_⟩
  rw [eq x hx]; dsimp only
  have := hB x (by unfold Box; unfold radius at hx; omega)
  omega

/-- If the lower endpoint is zero, a periodic rounded field is
available on the cylinder directly. -/
theorem Attain.before (uf : Attain b p q t m d) (hb : Stable b)
    (hp : 0 < p) (hq : 0 < q)
    (af : Affine p q (times n (normal t)) f) (lf : Fits l k f) (vl : Valid b l)
    (hk : 0 < k) (hd : 0 < d) (hn : 0 ≤ n) (gap : n*d < m*k) :
    Band b p q t (fun x => f x/k) := by
  by_cases h : n = 0
  · rw [h,times_zero] at af
    have a : Affine p q O (fun x => f x/k) := by
      intro x i; dsimp only; rw [af,dot_symm O,dot_zero]; simp
    exact band_flat hp hq t a (lf.good_floor hk vl)
  · exact (attain_zero hb p q t 1).middle uf hp hq (lf.good_floor hk vl)
      (af.normal_cyl.floor _) ((af.rate hp hq).floor hk) (by decide) hd hk (by omega) gap

theorem Attain.advance (uf : Attain b p q t m d) (hb : Stable b)
    (hp : 0 < p) (hq : 0 < q) (hk : 0 < k) (hd : 0 < d) (hc : 0 < c)
    (hn : 0 ≤ n) (ha : 0 ≤ a) (gap : n*d < m*k) (sm : n*c < a*k)
    (inCell : Member p q l (times n (normal t)) k)
    (outCell : Member p q l (times a (normal t)) c) (vl : Valid b l) :
    Attain b p q t a c := by
  obtain ⟨f,af,lf⟩ := inCell
  obtain ⟨g,ag,lg⟩ := outCell
  have bf := uf.before hb hp hq af lf vl hk hd hn gap
  exact ⟨_,bf.propagate_floor hp hq af ag lf lg vl hk hc ha sm,(ag.rate hp hq).floor hc⟩

end Arena.Slope
