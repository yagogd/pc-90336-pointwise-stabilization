import Arena.AltHeights
import Arena.AltPeak

/-! The selected profiles have exact contacts in every class. A forward
contact can always be used. For a backward perturbation only unmarked
classes are needed, since a trace contact forces a mark. -/
namespace Arena.Alt.Face.Match
open Arena.Slope

variable {f : Face} {b : Field} {D W w : Nat} {c : f.Rates b D}
  {A : f.Columns b D W w} (M : Match c A)

theorem contact (x : Site) :
    ∃ y, repOf f.p f.q y = repOf f.p f.q x ∧ 0 ≤ f.Z y ∧
      f.Y y = M.level false x ∧ M.d*A.h y = M.profile false y + M.centre false x := by
  obtain ⟨z,hz,e⟩ := A.attain x (M.level false x)
  refine ⟨f.pt x z (M.level false x),f.rep_pt _ _ _,by rwa [Z_pt],f.Y_pt _ _ _,?_⟩
  rw [profile,Z_pt,Y_pt,offset_pt,centre,Columns.V_main,← e,Int.mul_sub,← Int.mul_assoc]
  omega

theorem upper (x z : Site) (hz : 0 ≤ f.Z z)
    (hy : (f.Y z-M.level false x).natAbs ≤ w) :
    M.d*A.h z ≤ M.profile false z + M.centre false x ∧
    (M.d*A.h z = M.profile false z + M.centre false x →
      A.h z - f.m*f.Z z = A.U z (f.Y z)) := by
  have cmp := M.compare false false x z (f.Y z) hy
  rw [Columns.V_main] at cmp
  have dom := Int.mul_le_mul_of_nonneg_left (A.U_read z hz) (Int.le_of_lt M.den)
  rw [Int.mul_sub,← Int.mul_assoc] at dom
  unfold profile
  constructor
  · omega
  intro e
  have h : M.d*(A.h z-f.m*f.Z z) = M.d*A.U z (f.Y z) := by
    rw [Int.mul_sub,← Int.mul_assoc]; omega
  exact Int.eq_of_mul_eq_mul_left (Int.ne_of_gt M.den) h

theorem traced (x z : Site) (hm : f.m = 0) (hg : A.h z ≤ A.G z)
    (hy : (f.Y z-M.level false x).natAbs ≤ w)
    (eq : M.d*A.h z = M.profile false z + M.centre false x) : ¬ M.Q z := by
  have cmp := M.compare false true x z (f.Y z) hy
  have h : A.h z ≤ A.V true z (f.Y z) := by
    rw [f.cyl_decomp A.trace.period z] at hg
    exact Int.le_trans hg (A.lower_shadow hm z _)
  have := Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt M.den)
  rw [profile,hm,Int.mul_zero,Int.zero_mul] at eq
  unfold Q; omega

theorem peak {σ : Int} {P : Site → Prop}
    (opt : σ = 1 ∨ (σ = -1 ∧ ∀ x, P x → M.Q x)) (x : Site) :
    f.Peak b (M.profile false) M.d P σ w x := by
  intro _
  obtain ⟨y,hr,hz,hy,eq⟩ := M.contact x
  obtain ⟨T,cut⟩ := A.edge
  refine ⟨A.h,y,M.centre false x,max T 0,A.phys.1,hr,hz,eq,?_⟩
  intro z hZ hY
  rw [hy] at hY
  obtain ⟨bound,e⟩ := M.upper x z hZ hY
  refine ⟨bound,?_⟩
  intro he pz
  have := M.within false x
  obtain ⟨lo,hi⟩ := cut z hZ (by omega) (e he)
  refine ⟨lo,?_⟩
  rcases opt with rfl|⟨rfl,q⟩
  · rw [Int.neg_one_mul]; omega
  · rcases hi with le|⟨hm,hg⟩
    · rw [Int.neg_neg,Int.one_mul]; omega
    exact False.elim (M.traced x z hm hg hY he (q z pz))

theorem ready (g : Face) :
    ∃ K : Nat, ∀ {b : Field} {D W w : Nat} {c : g.Rates b D} {A : g.Columns b D W w},
      K ≤ w → Axial b g.p g.q → ∀ M : Match c A,
      g.Perturb b (M.profile false) M.d (fun _ => True) 1 ∧
      g.Perturb b (M.profile false) M.d M.Q (-1) := by
  obtain ⟨u,h⟩ := g.perturb_width 1 (Or.inl rfl)
  obtain ⟨v,j⟩ := g.perturb_width (-1) (Or.inr rfl)
  refine ⟨u+v,?_⟩
  intro b D W w c A le per M
  refine ⟨h per (M.affine false) M.den M.vector_t (fun _ _ => Iff.rfl) ?_,
    j per (M.affine false) M.den M.vector_t M.periodic ?_⟩
  · exact fun x => (M.peak (P:=fun _ => True) (σ:=1) (Or.inl rfl) x).mono (by omega)
  · exact fun x =>
      (M.peak (P:=M.Q) (σ:= -1) (Or.inr ⟨rfl,fun _ e => e⟩) x).mono (by omega)

end Arena.Alt.Face.Match
