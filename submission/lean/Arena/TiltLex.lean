import Arena.TiltFront
import Arena.TiltFace

/-! From lexicographic quota labels to one full periodic template and
two successive rational perturbations. At the second step only exact
ties in the first labels can still be active. -/
namespace Arena.Slope

open Arena.Point

def lexStep (M : Int) (g F : Signed) : Signed := fun x => M*g x + F x

def NextStep (b : Field) (p q : Nat) (M : Int) (g F G : Signed) : Prop :=
  ∃ l, TPeriodic p q l ∧ Valid b l ∧ Fits l M (lexStep M g F) ∧
    ∀ x y, Tight l M (lexStep M g F) x y → G x ≤ G y

variable {b : Field} {p q : Nat} {s t x y v w a z i e n : Site}
  {F G H f g : Signed} {l : Template} {k d c M : Int}

theorem dot_sum (a b t : Site) : dot (shift a b) t = dot a t + dot b t := by
  rw [dot_symm (shift _ _) t,dot_shift,dot_symm t a,dot_symm t b]

theorem dot_neg (a b : Site) : dot (neg a) b = -dot a b := by
  simp only [dot,neg,Int.neg_mul]; omega

theorem full_neg (p q : Nat) (X t : Site) :
    dot (fullSlope p q (neg X)) t = -dot X (lattice p q t) := by
  rw [← physical_as_index,dot_neg]

theorem lex_invariant (aF : Affine p q v F) (aG : Affine p q w G) :
    Invariant p q (Lex F G) := by
  intro x y i
  unfold Lex; rw [aF,aF,aG,aG]; omega

theorem Affine.lex (ag : Affine p q v g) (aF : Affine p q w F) (M : Int) :
    Affine p q (shift (times M v) w) (lexStep M g F) := (ag.scale M).add aF

theorem lex_tie (lg : Fits l 1 g) (lf : Fits l (M-1) (lexStep (M-1) g F))
    (tight : Tight l M (lexStep M g F) x y) :
    Tight l 1 g x y ∧ F x = F y := by
  obtain ⟨e,eq⟩ := tight
  have a := lg x y e
  have c := lf x y e
  simp only [lexStep,Int.sub_mul,Int.one_mul] at a c eq
  have old : l x y = g y-g x := by omega
  rw [old,Int.mul_sub] at eq
  exact ⟨⟨e,by omega⟩,by omega⟩

theorem lex_step (hp : 0 < p) (hq : 0 < q)
    (ag : Affine p q v g) (aF : Affine p q w F) (aG : Affine p q a G)
    (quota : ∀ x, SQuota (res b g) (Lex F G x) x) :
    ∃ B : Int, 0 < B ∧ ∀ M : Int, B ≤ M → NextStep b p q M g F G := by
  let l := lowerRow g (Lex F G)
  have pl : TPeriodic p q l := lower_periodic ag (lex_invariant aF aG)
  have vl : Valid b l := lower_valid _ quota
  have lg : Fits l 1 g := lower_fits g _
  have tie (x y : Site) (h : Tight l 1 g x y) : Lex F G x y := lower_tight h
  obtain ⟨B,hB,fit⟩ := lg.perturb hp hq aF (fun x y e => (tie x y e).1)
  simp only [Int.mul_one] at fit
  refine ⟨B+1,by omega,?_⟩
  intro M hm
  refine ⟨l,pl,vl,fit M (by omega),?_⟩
  intro x y h
  obtain ⟨a,c⟩ := lex_tie lg (fit (M-1) (by omega)) h
  exact (tie _ _ a).2 c

theorem NextStep.perturb {f : Face} (step : NextStep b f.p f.q M g F G)
    (h : Affine f.p f.q v (lexStep M g F)) (aG : Affine f.p f.q w G)
    (touch : dot v f.t = M*f.m) (pos : 0 < M) (dir : 0 < c*dot w f.t) :
    f.Perturb b (lexStep M g F) M (fun _ => True) c := by
  obtain ⟨l,pl,vl,lf,tie⟩ := step
  obtain ⟨B,hB,mem⟩ := lf.tangent f.hp f.hq h aG tie
  refine ⟨l,_,_,pl,fun x _ => vl x,lf,Int.mul_pos hB pos,mem B (Int.le_refl _),?_⟩
  rw [dot_sum,dot_left,touch,Int.mul_assoc B M]
  rw [show B*(M*f.m)+dot w f.t-B*(M*f.m) = dot w f.t by omega]
  exact dir

end Arena.Slope
