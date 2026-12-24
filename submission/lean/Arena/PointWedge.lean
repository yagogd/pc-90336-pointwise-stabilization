import Arena.PointSink

/-!
Realizing a simultaneous double offer by a wedge cut. The integer primary
height leaves a whole gap at the switch between the two tie-breakers.
Therefore only one secondary choice can be tight at a site. This works
also for signed residuals and avoids a recurrence assumption at each rise.
-/
namespace Arena.Point

open Arena.Slope

variable {b : Field} {a f g h F G H L R : Signed} {p q D : Nat}
variable {n x y z u X Y v : Site} {I P : Site → Prop}

def WedgeMasks (a : Signed) (P : Site → Prop) (X Y : Site) : Prop :=
  ∀ r : Nat, ∃ M : Site → Prop, (∀ x, M x → P x) ∧
    (∀ x, radius x ≤ r → P x → M x) ∧ (∀ x, M x → SQuota a M x) ∧
    ∀ l : Int, ∃ B : Nat, ∀ x, M x → l ≤ projection X x → l ≤ projection Y x → radius x ≤ B

private def slack (D : Nat) (k t : Int) := (4*(D:Int)+1)*(t+k)+2*D

private theorem slack_low {k t : Int} (below : t+k < 0) : slack D k t < -2*(D:Int) := by
  have cmp := Int.mul_le_mul_of_nonneg_left (show t+k ≤ -1 by omega)
    (show 0 ≤ 4*(D:Int)+1 by omega)
  rw [Int.mul_neg_one] at cmp
  unfold slack
  omega

private theorem slack_high {k t : Int} (above : 0 ≤ t+k) : 2*(D:Int) ≤ slack D k t := by
  have := Int.mul_nonneg (show 0 ≤ 4*(D:Int)+1 by omega) above
  unfold slack
  omega

private theorem slack_large {k t c : Int} (above : 0 ≤ t+k) (big : c ≤ t+k) :
    c ≤ slack D k t := by
  have := Int.mul_le_mul_of_nonneg_right (show 1 ≤ 4*(D:Int)+1 by omega) above
  rw [Int.one_mul] at this
  unfold slack
  omega

private theorem slack_mono {k t s : Int} (h : t ≤ s) : slack D k t ≤ slack D k s := by
  have := Int.mul_le_mul_of_nonneg_left (show t+k ≤ s+k by omega)
      (show 0 ≤ 4*(D:Int)+1 by omega)
  unfold slack
  omega

private theorem slack_strict {k t s : Int} (h : t < s) :
    slack D k t + D ≤ slack D k s := by
  have cmp := Int.mul_le_mul_of_nonneg_left (show t+k+1 ≤ s+k by omega)
      (show 0 ≤ 4*(D:Int)+1 by omega)
  rw [Int.mul_add _ (t+k),Int.mul_one] at cmp
  unfold slack
  omega

private def Wedge (P : Site → Prop) (F G H : Signed) (D : Nat) (k : Int) (x : Site) : Prop :=
  P x ∧ 0 ≤ slack D k (F x) + G x ∧ 0 ≤ slack D k (F x) + H x

private theorem safe_level {k : Int} (hx : Wedge P F G H D k x)
    (sum : G x + H x ≤ 2*(D:Int)) : 0 ≤ F x + k := by
  apply Int.le_of_not_gt
  intro neg
  have := slack_low (D:=D) neg
  have := hx.2.1
  have := hx.2.2
  omega

private theorem side_safe {k : Int} (hx : Wedge P F G H D k x)
    (bg : SlopeBound G D) (bh : SlopeBound H D)
    (safe : (D:Int) ≤ slack D k (F x) + H x)
    (e : Adj x y) (py : P y) (allowed : Lex F G x y) : Wedge P F G H D k y := by
  have fromH := bh _ _ e.symm
  have t := slack_mono (D:=D) (k:=k) allowed.1
  refine ⟨py,?_,by omega⟩
  by_cases eq : F x = F y
  · have := allowed.2 eq
    have := hx.2.1
    omega
  · have := bg _ _ e.symm
    have := hx.2.1
    have := slack_strict (D:=D) (k:=k) (show F x < F y by have := allowed.1; omega)
    omega

private theorem wedge_quota (k : Int) (bg : SlopeBound G D) (bh : SlopeBound H D)
    (sum : ∀ x, -2*(D:Int) ≤ G x + H x ∧ G x + H x ≤ 2*(D:Int))
    (first : ∀ x, P x → SQuota a (fun y => P y ∧ Lex F G x y) x)
    (last : ∀ x, P x → SQuota a (fun y => P y ∧ Lex F H x y) x)
    (hx : Wedge P F G H D k x) : SQuota a (Wedge P F G H D k) x := by
  have pos := slack_high (D:=D) (safe_level hx (sum x).2)
  by_cases h : (D:Int) ≤ slack D k (F x) + H x
  · exact (first x hx.1).mono (fun _ e p => side_safe hx bg bh h e p.1 p.2)
  · have hg : (D:Int) ≤ slack D k (F x) + G x := by have := (sum x).1; omega
    have hx' : Wedge P F H G D k x := ⟨hx.1,hx.2.2,hx.2.1⟩
    apply (last x hx.1).mono
    intro y e p
    have use := side_safe hx' bh bg hg e p.1 p.2
    exact ⟨p.1,use.2.2,use.2.1⟩

private theorem covers_ball (P : Site → Prop) (F G H : Signed) (D r : Nat) :
    ∃ k : Int, ∀ x, radius x ≤ r → P x → Wedge P F G H D k x := by
  obtain ⟨a,ma⟩ := finite_signed_bound F r
  obtain ⟨g,mg⟩ := finite_signed_bound G r
  obtain ⟨h,mh⟩ := finite_signed_bound H r
  let k := (a:Int)+g+h
  refine ⟨k,?_⟩
  intro x hx px
  have inR : Box r x := by unfold Box; unfold radius at hx; omega
  have := ma x inR
  have := mg x inR
  have := mh x inR
  have pos : 0 ≤ F x+k := by unfold k; omega
  have := slack_large (D:=D) (c:=-G x) pos (by unfold k; omega)
  have := slack_large (D:=D) (c:=-H x) pos (by unfold k; omega)
  exact ⟨px,by omega,by omega⟩

theorem finite_label (hp : 0 < p) (hq : 0 < q) (L : Signed) :
    ∃ D : Nat, ∀ x, (L (repOf p q x)).natAbs ≤ D := by
  obtain ⟨d,h⟩ := bound_list (fun r => (L r).natAbs) (residuesBox p q)
  exact ⟨d,fun x => h _ (repOf_mem hp hq x)⟩

private theorem wedge_cutoff (det : determinant X Y ≠ 0) (k : Int)
    (bg : ∀ x, (L (repOf p q x)).natAbs ≤ D)
    (bh : ∀ x, (R (repOf p q x)).natAbs ≤ D)
    (bf : ∀ x, (H (repOf p q x)).natAbs ≤ D) (l : Int) :
    ∃ B : Nat, ∀ x, Wedge P (primary p q Y H) (secondary p q X L)
        (secondary p q (neg X) R) D k x →
      l ≤ projection X x → l ≤ projection Y x → radius x ≤ B := by
  let A := slack D k ((D:Int)-l)
  let T := l.natAbs + A.natAbs + D + k.natAbs
  refine ⟨(radius X+radius Y)*T,?_⟩
  intro x hx lowX lowY
  apply NearBox.radius_bound det
  have := bg x
  have := bh x
  have := bf x
  have sum : secondary p q X L x + secondary p q (neg X) R x ≤ 2*(D:Int) := by
    simp only [secondary,projection_neg]; omega
  have floor := safe_level hx sum
  have cap : slack D k (primary p q Y H x) ≤ A :=
    slack_mono (by unfold primary; omega)
  have high := hx.2.2
  simp only [primary,secondary,projection_neg] at floor cap high
  unfold NearBox T
  omega

theorem Offered.wedge (h : Offered a p q X Y true I) (hp : 0 < p) (hq : 0 < q)
    (det : determinant X Y ≠ 0) : WedgeMasks a (Indexed p q I) X Y := by
  obtain ⟨H,⟨L,first⟩,second⟩ := h
  obtain ⟨R,last⟩ := second rfl
  let F := primary p q Y H
  let G := secondary p q X L
  let J := secondary p q (neg X) R
  obtain ⟨A,b1⟩ := finite_label hp hq L
  obtain ⟨B,b2⟩ := finite_label hp hq R
  obtain ⟨C,b3⟩ := finite_label hp hq H
  obtain ⟨U,step1⟩ := (affine_secondary p q X L).slope_bound hp hq
  obtain ⟨V,step2⟩ := (affine_secondary p q (neg X) R).slope_bound hp hq
  let D := A+B+C+U+V
  have bg (x : Site) : (L (repOf p q x)).natAbs ≤ D := by have := b1 x; unfold D; omega
  have bh (x : Site) : (R (repOf p q x)).natAbs ≤ D := by have := b2 x; unfold D; omega
  have bf (x : Site) : (H (repOf p q x)).natAbs ≤ D := by have := b3 x; unfold D; omega
  have sg : SlopeBound G D := by
    intro x y e
    have := step1 x y e
    unfold G D
    omega
  have sj : SlopeBound J D := by
    intro x y e
    have := step2 x y e
    unfold J D
    omega
  have sum (x : Site) : -2*(D:Int) ≤ G x + J x ∧ G x + J x ≤ 2*(D:Int) := by
    have := bg x
    have := bh x
    simp only [G,J,secondary,projection_neg]
    omega
  have g (x : Site) (hx : Indexed p q I x) :
      SQuota a (fun y => Indexed p q I y ∧ Lex F G x y) x :=
    (first x hx).mono (fun _ _ h => allowed_iff.mp h)
  have j (x : Site) (hx : Indexed p q I x) :
      SQuota a (fun y => Indexed p q I y ∧ Lex F J x y) x :=
    (last x hx).mono (fun _ _ h => allowed_iff.mp h)
  intro r
  obtain ⟨k,cover⟩ := covers_ball (Indexed p q I) F G J D r
  exact ⟨_,fun _ h => h.1,cover,fun _ h => wedge_quota k sg sj sum g j h,
    wedge_cutoff det k bg bh bf⟩

end Arena.Point
