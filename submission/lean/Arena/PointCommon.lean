import Arena.PointRelative

/-!
Select one accessible phase for both orientations. The proof uses a
sink of each orientation separately, so a recurrent normalization is
unnecessary between individual rises. All finite lists bound normalized
profiles, including those with signed residuals.
-/
namespace Arena.Point

open Arena.Slope

structure Pool (b : Field) (p q : Nat) (v : Site) (D : Nat) (valid : Signed → Prop) : Prop where
  hp : 0 < p
  hq : 0 < q
  per : Axial b p q
  start : ∃ f, valid f
  aff : ∀ f, valid f → Affine p q v f
  bound : ∀ f, valid f → SlopeBound f D
  good : ∀ f, valid f → Good b f

def Block (b : Field) (p q : Nat) (valid : Signed → Prop) (X Y : Site) (dual : Bool) : Prop :=
  ∀ f, valid f → ¬ TotalOffer (res b f) p q X Y dual

def Rises (b : Field) (p q : Nat) (valid : Signed → Prop) (X Y : Site) (dual : Bool) : Prop :=
  ∀ f g, valid f → Up b p q X Y dual f g → valid g

structure TestDir (c : Field) (X Y : Site) (dx dy : Bool) (u : Site) : Prop where
  ne : u ≠ O
  nx : 0 ≤ projection X u
  ny : 0 ≤ projection Y u
  polar : Polar c u
  simpleX : dx = false → 0 < projection Y u
  simpleY : dy = false → 0 < projection X u

def Directions (b : Field) (p q : Nat) (valid : Signed → Prop)
    (X Y : Site) (dx dy : Bool) : Prop :=
  ∀ f c, valid f → PhaseData b c p q f → Recurrent c → ∃ u, TestDir c X Y dx dy u

def PairPhase (b : Field) (p q : Nat) (valid : Signed → Prop) (X Y : Site) (dx dy : Bool) : Prop :=
  ∃ f c u, valid f ∧ PhaseData b c p q f ∧ Recurrent c ∧ TestDir c X Y dx dy u ∧
    (¬ ReverseOffer c p q X Y dx) ∧ (¬ ReverseOffer c p q Y X dy)

def SidePhase (b : Field) (p q : Nat) (valid : Signed → Prop) (X Y : Site) : Prop :=
  ∃ f c u, valid f ∧ PhaseData b c p q f ∧ Recurrent c ∧ 0 < projection Y u ∧
    Polar c u ∧ (¬ ReverseOffer c p q X Y false) ∧ (¬ ReverseOffer c p q (neg X) Y false)

variable {b c : Field} {f g : Signed} {p q D : Nat} {n m x y z u X Y v w : Site}
variable {valid : Signed → Prop} {dx dy : Bool}

theorem TestDir.swap (dir : TestDir c X Y dx dy u) : TestDir c Y X dy dx u :=
  ⟨dir.ne,dir.ny,dir.nx,dir.polar,dir.simpleY,dir.simpleX⟩

theorem Directions.swap (dir : Directions b p q valid X Y dx dy) :
    Directions b p q valid Y X dy dx := by
  intro f c hf data rec'
  obtain ⟨u,h⟩ := dir _ _ hf data rec'
  exact ⟨u,h.swap⟩

theorem PairPhase.swap (h : PairPhase b p q valid X Y dx dy) :
    PairPhase b p q valid Y X dy dx := by
  obtain ⟨f,c,u,hf,data,rec',dir,bx,by'⟩ := h
  exact ⟨f,c,u,hf,data,rec',dir.swap,by',bx⟩

theorem Pool.sink (pool : Pool b p q v D valid)
    (grow : Rises b p q valid X Y dx) (block : Block b p q valid X Y dx) :
    ∃ f c, valid f ∧ PhaseData b c p q f ∧ Recurrent c ∧ ¬ ReverseOffer c p q X Y dx := by
  obtain ⟨f,hf,no⟩ := offer_sink valid pool.hp pool.hq pool.start pool.aff pool.bound grow block
  obtain ⟨c,data,rec',forbid⟩ := data_of_sink pool.hp pool.hq pool.per
    (pool.aff _ hf) (pool.good _ hf) no
  exact ⟨f,c,hf,data,rec',forbid⟩

theorem pair_of_transverse (det : determinant X Y ≠ 0)
    (hf : valid f) (phase : PhaseData b c p q f) (rec' : Recurrent c)
    (dir : TestDir c X Y dx dy u) (ny : 0 < projection Y u)
    (blockX : ¬ ReverseOffer c p q X Y dx) (blockY : Block b p q valid Y X dy) :
    PairPhase b p q valid X Y dx dy := by
  refine ⟨f,c,u,hf,phase,rec',dir,blockX,?_⟩
  intro test
  exact (redirect phase rec' dir.polar (det_swap det) dir.ny dir.nx dir.simpleY
    test X Y ny dx).elim (blockY _ hf) blockX

theorem Pool.simple (pool : Pool b p q v D valid) (det : determinant X Y ≠ 0)
    (dir : Directions b p q valid X Y false dy)
    (grow : Rises b p q valid X Y false)
    (bx : Block b p q valid X Y false) (by' : Block b p q valid Y X dy) :
    PairPhase b p q valid X Y false dy := by
  obtain ⟨f,c,hf,data,rec',no⟩ := pool.sink grow bx
  obtain ⟨u,test⟩ := dir f c hf data rec'
  exact pair_of_transverse det hf data rec' test (test.simpleX rfl) no by'

theorem Pool.both (pool : Pool b p q v D valid) (det : determinant X Y ≠ 0)
    (dir : Directions b p q valid X Y dx dy)
    (growX : Rises b p q valid X Y dx) (growY : Rises b p q valid Y X dy)
    (bx : Block b p q valid X Y dx) (by' : Block b p q valid Y X dy) :
    PairPhase b p q valid X Y dx dy := by
  obtain ⟨f,c,hf,data,rec',no⟩ := pool.sink growX bx
  obtain ⟨g,d,hg,other,rec'',no'⟩ := pool.sink growY by'
  obtain ⟨u,test⟩ := dir f c hf data rec'
  by_cases eq : gauge f = gauge g
  · have same := data.same other eq
    subst d
    exact ⟨f,c,u,hf,data,rec',test,no,no'⟩
  obtain ⟨w,test'⟩ := dir g d hg other rec''
  obtain ⟨m,nm,hc,hd⟩ := data.parallel other (pool.aff _ hf) (pool.aff _ hg) rec' rec'' eq
  rcases one_transverse det test.ne test'.ne nm (hc _ test.polar) (hd _ test'.polar)
    test.ny test'.nx with pos|pos
  · exact pair_of_transverse det hf data rec' test pos no by'
  · exact (pair_of_transverse (det_swap det) hg other rec'' test'.swap pos no' bx).swap

theorem Pool.side (pool : Pool b p q v D valid)
    (dir : ∀ f c, valid f → PhaseData b c p q f → Recurrent c →
      ∃ u, 0 < projection Y u ∧ Polar c u)
    (grow : Rises b p q valid X Y false)
    (bx : Block b p q valid X Y false) (bn : Block b p q valid (neg X) Y false) :
    SidePhase b p q valid X Y := by
  obtain ⟨f,c,hf,data,rec',no⟩ := pool.sink grow bx
  obtain ⟨u,pos,pol⟩ := dir f c hf data rec'
  refine ⟨f,c,u,hf,data,rec',pos,pol,no,?_⟩
  intro test
  exact (redirect_simple data rec' pol pos test X false).elim (bn _ hf) no

end Arena.Point
