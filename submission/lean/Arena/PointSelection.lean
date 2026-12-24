import Arena.PointCommon

/-!
Geometric inputs to phase selection. Each premise is imposed only on
phases arising in the indicated local closure or cylinder.
-/
namespace Arena.Point

open Arena.Slope

variable {b c : Field} {f g : Signed} {p q D : Nat} {n m x y z u X Y v w t : Site}
variable {valid : Signed → Prop} {dx dy : Bool}

def DiskPhase (b : Field) (p q : Nat) (v : Site) (f : Signed) : Prop :=
  Affine p q v f ∧ Local b f

def BandPhase (b : Field) (p q : Nat) (v t : Site) (f : Signed) : Prop :=
  Affine p q v f ∧ Band b p q t f

theorem disk_pool (hp : 0 < p) (hq : 0 < q) (per : Axial b p q)
    (bound : GradientBound b D) (start : Accessible b p q v) :
    Pool b p q v D (DiskPhase b p q v) :=
  ⟨hp,hq,per,start,fun _ h => h.1,fun _ h => h.2.slope bound,fun _ h => h.2.good⟩

theorem band_pool (hp : 0 < p) (hq : 0 < q) (per : Axial b p q)
    (bound : GradientBound b D) (start : ∃ f, BandPhase b p q v t f) :
    Pool b p q v D (BandPhase b p q v t) :=
  ⟨hp,hq,per,start,fun _ h => h.1,fun _ h => h.2.local.slope bound,fun _ h => h.2.local.good⟩

theorem disk_rises (hp : 0 < p) (hq : 0 < q) (det : determinant X Y ≠ 0)
    (gx : ∀ f, Affine p q v f → Guide b f X)
    (gy : ∀ f, Affine p q v f → Guide b f Y) :
    Rises b p q (DiskPhase b p q v) X Y true :=
  fun _ _ hf step => ⟨step.affine hf.1,local_double hp hq det hf.2
    (gx _ hf.1) (gy _ hf.1) step⟩

theorem band_rises (hp : 0 < p) (hq : 0 < q)
    (pos : Aligned p q t Y) (base : ∀ f, Affine p q v f → LowCap p q t f) :
    Rises b p q (BandPhase b p q v t) X Y dx :=
  fun _ _ hf step => ⟨step.affine hf.1,band_rise hp hq hf.2 (base _ hf.1) pos step⟩

/-- Two double tests, from disk realizations and neighboring slopes. -/
theorem select_disk (hp : 0 < p) (hq : 0 < q) (per : Axial b p q)
    (bound : GradientBound b D) (start : Accessible b p q v)
    (det : determinant X Y ≠ 0)
    (gx : ∀ f, Affine p q v f → Guide b f X)
    (gy : ∀ f, Affine p q v f → Guide b f Y)
    (dir : Directions b p q (DiskPhase b p q v) X Y true true)
    (bx : Block b p q (DiskPhase b p q v) X Y true)
    (by' : Block b p q (DiskPhase b p q v) Y X true) :
    PairPhase b p q (DiskPhase b p q v) X Y true true :=
  (disk_pool hp hq per bound start).both det dir (disk_rises hp hq det gx gy)
    (disk_rises hp hq (det_swap det) gy gx) bx by'

/-- The simple test is placed first. Use PairPhase.swap for the other order. -/
theorem select_band (hp : 0 < p) (hq : 0 < q) (per : Axial b p q)
    (bound : GradientBound b D) (start : ∃ f, BandPhase b p q v t f)
    (det : determinant X Y ≠ 0)
    (pos : Aligned p q t Y) (base : ∀ f, Affine p q v f → LowCap p q t f)
    (dir : Directions b p q (BandPhase b p q v t) X Y false dy)
    (bx : Block b p q (BandPhase b p q v t) X Y false)
    (by' : Block b p q (BandPhase b p q v t) Y X dy) :
    PairPhase b p q (BandPhase b p q v t) X Y false dy :=
  (band_pool hp hq per bound start).simple det dir (band_rises hp hq pos base) bx by'

theorem select_segment (hp : 0 < p) (hq : 0 < q) (per : Axial b p q)
    (bound : GradientBound b D) (start : ∃ f, BandPhase b p q v t f)
    (pos : Aligned p q t Y) (base : ∀ f, Affine p q v f → LowCap p q t f)
    (dir : ∀ f c, BandPhase b p q v t f → PhaseData b c p q f → Recurrent c →
      ∃ u, 0 < projection Y u ∧ Polar c u)
    (bx : Block b p q (BandPhase b p q v t) X Y false)
    (bn : Block b p q (BandPhase b p q v t) (neg X) Y false) :
    SidePhase b p q (BandPhase b p q v t) X Y :=
  (band_pool hp hq per bound start).side dir (band_rises hp hq pos base) bx bn

theorem PairPhase.corner (h : PairPhase b p q valid X Y dx dy) (det : determinant X Y ≠ 0)
    (lower : ∀ f, valid f → Lower (Cone X Y) f)
    (test : ∀ f c u, valid f → PhaseData b c p q f → Recurrent c → TestDir c X Y dx dy u →
      AxisTest b f (Cone X Y) X Y u D dx ∧ AxisTest b f (Cone X Y) Y X u D dy) :
    ∃ f, valid f ∧ CornerPremise b f X Y D := by
  obtain ⟨f,c,u,hf,data,rec',dir,bx,by'⟩ := h
  exact ⟨f,hf,det,lower _ hf,c,p,q,data,.inr
    ⟨u,dx,dy,dir.ne,dir.nx,dir.ny,dir.polar,bx,by',test _ _ _ hf data rec' dir⟩⟩

theorem SidePhase.side (h : SidePhase b p q valid X Y) (det : determinant X Y ≠ 0)
    (lower : ∀ f, valid f → Lower (Side Y) f)
    (co : ∀ f, valid f → Coercive (Side Y) f Y) :
    ∃ f, valid f ∧ SidePremise b f X Y := by
  obtain ⟨f,c,u,hf,data,_,pos,pol,bx,bn⟩ := h
  exact ⟨f,hf,det,lower _ hf,c,p,q,data,.inr ⟨u,pos,pol,bx,bn,co _ hf⟩⟩

end Arena.Point
