import Arena.TiltShadow
import Arena.PointLinked
import Arena.AltCheck

/-! Discharge the face test in dimension two. The proof uses the
original period lattice throughout, including the case of omitted
incoming rows. -/
namespace Arena.Slope
open Arena.Point

structure Along (f : Face) (v : Site) (k : Int) : Prop where
  pos : 0 < k
  touch : dot v f.t = k*f.m
  lo : k*f.lo < dot v f.s
  hi : dot v f.s < k*f.hi

def Spans {b : Field} {D : Nat} {f : Face} (c : f.Rates b D) : Prop :=
  f.m = 0 → Attain b f.p f.q f.t c.left c.den ∧ Attain b f.p f.q f.t c.right c.den

def LinkedList (b : Field) (p q : Nat) (V : List Site) := ∀ w, w ∈ V ↔ Linked b p q w

variable {b : Field} {p q D D₀ : Nat} {v w t s : Site} {d F G : Signed}
  {l : Template} {k a j m n r : Int} {f : Face} {c : f.Rates b D} {V : List Site}

theorem Band.flip (bf : Band b p q (neg t) F) : Band b p q t F := by
  intro r
  obtain ⟨h,hh,ch,e⟩ := bf r
  have inv : Cyl (lattice p q t) h := by
    simpa only [lattice,neg,Int.neg_mul,Int.neg_neg] using ch.neg
  refine ⟨_,hh,inv,fun x hx => e x ?_⟩
  have eq : level p q (neg t) x = -level p q t x := by
    simp only [level,determinant,neg,Int.neg_mul]; omega
  rw [eq,Int.natAbs_neg]; exact hx

theorem Attain.flip (h : Attain b p q (neg t) n k) : Attain b p q t (-n) k := by
  obtain ⟨F,bf,B,hB⟩ := h
  refine ⟨F,bf.flip,B,fun x => ?_⟩
  have eq : level p q (neg t) x = -level p q t x := by
    simp only [level,determinant,neg,Int.neg_mul]; omega
  have a := hB x
  dsimp only at a ⊢
  rwa [eq,Int.mul_neg,← Int.neg_mul] at a

theorem Spans.of_top (up : TopRate b f.p f.q f.t n k)
    (low : TopRate b f.p f.q (neg f.t) m j)
    (high : c.right*k = n*c.den) (bottom : c.left*j = -m*c.den) : Spans c := by
  have cross : -c.left*j = m*c.den := by rw [Int.neg_mul,bottom,Int.neg_mul,Int.neg_neg]
  have low' := low.same (m:=-c.left) (by have := c.c₀; omega) c.den_pos cross
  intro _
  have att := low'.2.2.1.flip
  rw [Int.neg_neg] at att
  exact ⟨att,(up.same c.c₁ c.den_pos high).2.2.1⟩

theorem Along.band_of_special (h : Along f v k) (sp : Spans c) (spec : f.Special c v k)
    (af : Affine f.p f.q v F) (gf : Good b (fun x => Alt.Face.ceil k (F x))) :
    Band b f.p f.q f.t (fun x => Alt.Face.ceil k (F x)) := by
  obtain ⟨zero,alt⟩ := spec
  have eq : dot v f.t = 0 := by rw [h.touch,zero,Int.mul_zero]
  have av : Affine f.p f.q (times (dot v f.s) (normal f.t)) F := by
    rwa [← normal_decomp f.orientation eq]
  have cyl : Cyl (lattice f.p f.q f.t) (fun x => Alt.Face.ceil k (F x)) := by
    intro x; dsimp only; rw [af.cyl eq]
  rcases alt with plain|⟨a,g⟩
  · have vz : v = O := by rw [normal_decomp f.orientation eq,plain,times_zero]
    rw [vz] at af
    apply band_flat f.hp f.hq _ _ gf
    intro x i; dsimp only; rw [af,dot_symm O,dot_zero]; simp
  · obtain ⟨bt,atop⟩ := sp zero
    have rr : Rate f.p f.q f.t (fun x => Alt.Face.ceil k (F x)) (dot v f.s) k :=
      Near.ceil (av.rate f.hp f.hq) h.pos
    exact bt.middle atop f.hp f.hq gf cyl rr c.den_pos c.den_pos h.pos
      (by rw [Int.mul_comm c.left,Int.mul_comm (dot v f.s)]; exact a)
      (by rw [Int.mul_comm (dot v f.s),Int.mul_comm c.right]; exact g)

theorem Along.incoming (h : Along f v k) (u : Setting b f.p f.q D₀ d)
    (xp : Exposed b f.p f.q v k f.t) (af : Affine f.p f.q v F)
    (P : f.Perturb b F k (fun _ => True) (-1)) :
    Local b (fun x => Alt.Face.ceil k (F x)) := by
  obtain ⟨l,w,a,_,vl,lf,ha,mw,gt⟩ := P
  have lt : dot w f.t < a*f.m := by omega
  apply xp.incoming u af lf (fun x => vl x trivial) ha mw
  rw [h.touch,show a*(k*f.m) = k*(a*f.m) by grind]
  exact Int.mul_lt_mul_of_pos_left lt h.pos

theorem Along.shadow (h : Along f v k) (u : Setting b f.p f.q D₀ d)
    (xp : Exposed b f.p f.q v k f.t) (af : Affine f.p f.q v F)
    (shadow : f.Shadow c v F k) :
    Local b (fun x => Alt.Face.ceil k (F x)) := by
  obtain ⟨_,_,_,G,_,le,_,band,l,w,a,_,vl,lf,ha,mw,gt⟩ := shadow
  have lt : dot w f.t < a*f.m := by omega
  have bg : Band b f.p f.q f.t (fun x => Alt.Face.ceil k (G x)) := band
  apply xp.incoming_shadow u af lf vl ha mw _ le bg.local
  rw [h.touch,show a*(k*f.m) = k*(a*f.m) by grind]
  exact Int.mul_lt_mul_of_pos_left lt h.pos

theorem Along.no_exit (h : Along f v k) (u : Setting b f.p f.q D₀ d)
    (xp : Exposed b f.p f.q v k f.t) (af : Affine f.p f.q v F)
    (P : f.Perturb b F k (fun _ => True) 1)
    (loc : Local b (fun x => Alt.Face.ceil k (F x))) : False := by
  obtain ⟨l,w,a,pl,vl,lf,ha,mw,gt⟩ := P
  have lt : a*f.m < dot w f.t := by omega
  apply xp.no_exit u ((af.near f.hp f.hq).ceil h.pos) loc pl (fun x => vl x trivial)
    (lf.ceil h.pos) ⟨F,af,lf⟩ ha mw
  rw [h.touch,show a*(k*f.m) = k*(a*f.m) by grind]
  exact Int.mul_lt_mul_of_pos_left lt h.pos

theorem no_face_violation (u : Setting b f.p f.q D₀ d) (plane : HasPlane V)
    (mem : LinkedList b f.p f.q V) (fa : Facet V f) (sp : Spans c) : ¬ f.Violation c := by
  rintro ⟨v,F,k,hk,af,touch,lo,hi,out,cases⟩
  have along : Along f v k := ⟨hk,touch,lo,hi⟩
  have xp := fa.exposed plane mem hk touch lo hi
  apply along.no_exit u xp af out
  rcases cases with spec | inc | sh
  · obtain ⟨l,_,_,_,vl,lf,_⟩ := out
    exact (along.band_of_special sp spec af ((lf.ceil hk).good (fun x => vl x trivial))).local
  · exact along.incoming u xp af inc
  · exact along.shadow u xp af sh

end Arena.Slope
