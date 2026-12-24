import Arena.PointSelection
import Arena.PointPatch

/-!
Recurrent normalization by finite forts. If normalization fails, the same
reachable phase admits every total offer, including both simultaneous tie
breaks. This local obstruction replaces an asymptotic interior argument.
-/
namespace Arena.Point

open Arena.Slope

variable {b c : Field} {f g : Signed} {p q D : Nat} {n m x y z u X Y v w i t : Site}
variable {valid : Signed → Prop}

def FreePhase (b : Field) (p q : Nat) (f : Signed) : Prop :=
  ∀ X Y dual, TotalOffer (res b f) p q X Y dual

def Normalize (b : Field) (p q : Nat) (valid : Signed → Prop) : Prop :=
  (∃ f, valid f ∧ Split b p q f) ∨ ∃ f, valid f ∧ FreePhase b p q f

theorem Pool.normalize (pool : Pool b p q v D valid)
    (grow : ∀ f, valid f → ∀ P, SmallMask (res b f) P →
      valid (raise f (Indexed p q (Foot p q P)))) : Normalize b p q valid := by
  by_cases stop : ∃ f, valid f ∧ Split b p q f
  · exact .inl stop
  have move (w : Subtype valid) :
      ∃ s : Subtype valid, ∀ X Y dual, Up b p q X Y dual w.val s.val := by
    obtain ⟨P,hP⟩ := (small_or_split pool.hp pool.hq pool.per
        (pool.aff _ w.property) (pool.good _ w.property)).resolve_right
          (fun e => stop ⟨w.val,w.property,e⟩)
    exact ⟨⟨_,grow _ w.property _ hP⟩,hP.up pool.hp pool.hq pool.per (pool.aff _ w.property)⟩
  obtain ⟨next',step⟩ := Classical.axiomOfChoice move
  obtain ⟨z,hz⟩ := pool.start
  let path : Nat → Subtype valid := Nat.rec (motive:=fun _ => Subtype valid)
    ⟨z,hz⟩ (fun _ q => next' q)
  let F (i : Nat) := (path i).val
  have good (i : Nat) : valid (F i) := (path i).property
  have rise (i : Nat) (X Y : Site) (dual : Bool) :
      Up b p q X Y dual (F i) (F (i+1)) := step (path i) X Y dual
  obtain ⟨i,j,lt,_,k,pos,same⟩ := phase_repeat pool.hp pool.hq F
    (fun i => pool.aff _ (good i)) (fun i => pool.bound _ (good i))
    (fun i => (rise i O O false).le) (fun i => (rise i O O false).strict)
  refine .inr ⟨_,good i,?_⟩
  intro X Y dual
  have history (t : Nat) (ht : i ≤ t) : History b p q X Y dual (F i) (F t) := by
    induction ht with
    | refl => exact .start
    | step _ ih => exact ih.next (rise _ _ _ _)
  exact (history j (Nat.le_of_lt lt)).total pool.hp pool.hq (pool.aff _ (good i)) pos same

theorem normalize_disk (hp : 0 < p) (hq : 0 < q) (per : Axial b p q)
    (bound : GradientBound b D) (start : Accessible b p q v) :
    Normalize b p q (DiskPhase b p q v) :=
  (disk_pool hp hq per bound start).normalize fun _ hf _ h =>
    ⟨affine_raise hf.1 _,h.disk hp hq per hf.1 hf.2⟩

theorem normalize_band (hp : 0 < p) (hq : 0 < q) (per : Axial b p q)
    (bound : GradientBound b D) (start : ∃ f, BandPhase b p q v t f) :
    Normalize b p q (BandPhase b p q v t) :=
  (band_pool hp hq per bound start).normalize fun _ hf _ h =>
    ⟨affine_raise hf.1 _,h.band hp hq per hf.1 hf.2⟩

theorem Normalize.recurrent (h : Normalize b p q valid)
    (excluded : ∀ f, valid f → ¬ FreePhase b p q f) :
    ∃ f c, valid f ∧ PhaseData b c p q f ∧ Recurrent c := by
  obtain ⟨f,hf,c,data,rec'⟩ := h.resolve_right
    (fun ⟨f,hf,free⟩ => excluded f hf free)
  exact ⟨f,c,hf,data,rec'⟩

end Arena.Point
