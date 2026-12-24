import Arena.AltBandSearch

/-! Continuation of just the upper half of a finite cylinder witness. -/
namespace Arena.Alt.Face
open Arena.Slope

variable {b : Field} {f : Face} {g h : Signed} {D H : Nat} {k : Int}

def Half (f : Face) (b : Field) (g h : Signed) (k : Int) : Prop :=
  (∀ x, 0 ≤ f.Y x → At b h x) ∧ (∃ K : Int, ∀ x, 0 ≤ f.Y x → h x ≤ K) ∧
  Cyl f.T h ∧ ∀ x, (f.Y x).natAbs ≤ f.collar k → h x = g x

theorem rising_half (per : Axial b f.p f.q) (cy : Cyl f.T g)
    (yes : f.risingTest b D k g = true) : ∃ h, f.Half b g h k := by
  simp only [risingTest,tableCheck,List.any_eq_true,List.mem_range] at yes
  obtain ⟨v,_,i,_,j,le,ok⟩ := yes
  have tr := trial_of_check per cy (f.read_cyl D k g v) (by omega) ok
  obtain ⟨K,hK⟩ := bounded_cylinder (f:=f) tr.cyl j
  obtain ⟨h,ad,bd,cyl,eq⟩ := tr.seam.half per tr.next (by omega) tr.drift tr.cyl tr.ok
    ⟨K,fun x a d => hK x (by omega)⟩
  refine ⟨h,ad,bd,cyl,?_⟩
  intro x hx
  have := tr.start
  have := tr.next
  exact (eq x (by omega)).trans (tr.same x hx)

theorem Patch.short (u : f.Patch b D H g h) (per : Axial b f.p f.q) :
    ∃ n : Int, n ≤ (f.limit D H : Int) ∧ f.Ends b D H g n := by
  obtain ⟨j,hj⟩ := u.end_exists
  obtain ⟨n,hn,short⟩ := min_at (f.Ends b D H g) Int.toNat j hj
  refine ⟨n,?_,hn⟩
  obtain ⟨h,a,d,v,ha,lt,hd,last⟩ := hn
  have pre : a ≤ H + ((f.colours D).length:Int) := by
    apply Classical.byContradiction
    intro bad
    obtain ⟨i,j,c,hi,hij,hj,e⟩ := v.repeat_from H (by omega)
    have := short (n-(j-i)) ⟨_,a-(j-i),d,e.preserve per v hi,by omega,by omega,hd,
      e.before last (by omega) lt⟩
    omega
  have post : n ≤ a + (f.colours D).length := by
    apply Classical.byContradiction
    intro bad
    obtain ⟨i,j,c,hi,hij,hj,e⟩ := v.repeat_from a (by omega)
    by_cases nonpos : c ≤ 0
    · have := short j ⟨h,i,c,v,by omega,hij,nonpos,e⟩
      omega
    have := short (n-(j-i)) ⟨_,a,d-c,e.preserve per v (by omega),ha,by omega,by omega,
      e.inside last hi (by omega)⟩
    omega
  unfold limit; omega

theorem Patch.rising (per : Axial b f.p f.q) (u : f.Patch b D (f.collar k) g h) :
    f.risingTest b D k g = true := by
  obtain ⟨j,hj,h,i,c,v,start,lt,hc,seam⟩ := u.short per
  obtain ⟨w,hw,eq⟩ := v.table k
  have ht : f.Trial b k g (f.readTable D k g w) i j c := by
    refine ⟨f.read_cyl _ _ _ _,start,lt,hc,?_,?_,?_⟩
    · intro x hx
      exact (eq x (by unfold spanBound; omega)).trans (v.same x hx)
    · intro x hx hy
      apply (v.phys.1 x).lift (eq x (by unfold spanBound; omega))
      intro y he
      have := f.Y_adj he
      exact Int.le_of_eq (eq y (by unfold spanBound; omega)).symm
    intro x hx
    rw [eq _ (by rw [Y_tr]; unfold spanBound; omega),eq _ (by rw [Y_tr]; unfold spanBound; omega)]
    exact seam x hx
  have check := ht.passes D
  simp only [risingTest,tableCheck,List.any_eq_true,List.mem_range]
  refine ⟨w,hw,i.toNat,by omega,j.toNat,by omega,?_⟩
  rwa [Int.toNat_of_nonneg (by omega : 0 ≤ i),Int.toNat_of_nonneg (by omega : 0 ≤ j)]

end Arena.Alt.Face
