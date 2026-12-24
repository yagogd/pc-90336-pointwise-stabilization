import Arena.FiniteLinePass
import Arena.TiltRadius
import Arena.PointLine

/-! When the linked increments span one line, maximizing the integral
rates which are both linked and attained suffices. A hypothetical pass
would expose a higher integral member of the outgoing template. On a
line this member itself is an attainable rate. Both orientations of the
cylinder are treated separately, allowing one endpoint to be zero. -/

namespace Arena.Slope

variable {b : Field} {p q D : Nat} {t s w : Site} {n a : Int} {d : Signed}

theorem Shares.attain (share : Shares b p q O (times a (normal t)))
    (hp : 0 < p) (hq : 0 < q) (pos : 0 < a) : Attain b p q t a 1 := by
  obtain ⟨l,_,vl,⟨f,af,lf⟩,⟨g,ag,lg⟩⟩ := share
  have bf := band_flat hp hq t af (lf.good vl)
  have flat : Affine p q (times 0 (normal t)) f := by rwa [times_zero]
  have rg := ag.rate hp hq
  exact ⟨g,bf.propagate hp hq lf lg vl ag.normal_cyl (flat.rate hp hq) rg
    (by decide) (by decide) (Int.le_of_lt pos) (by omega),rg⟩

theorem Pass.higher_integer (pass : Pass b p q t n 1)
    (fr : Frame p q t s) (hb : Stable b) (hn : 0 ≤ n)
    (atn : Attain b p q t n 1) (link : Linked b p q (times n (normal t))) :
    ∃ w, Linked b p q w ∧ n < dot w s ∧
      (dot w t = 0 → Attain b p q t (dot w s) 1) := by
  obtain ⟨a,c,l,pl,vl,hc,_,gap,enter,leave,high,all⟩ :=
    pass.linked hb fr.hp fr.hq (by decide) hn atn link.anchor
  have above : c*n < dot (times a (normal t)) s := by
    rw [dot_left,normal_dot,fr.det,Int.mul_comm c n]
    exact gap
  obtain ⟨w,mw,big⟩ := leave.integer_outside fr.hp fr.hq pl hc above
  refine ⟨w,all w mw,big,fun zero => ?_⟩
  have out : Member p q l (times (dot w s) (normal t)) 1 := by
    rw [← Point.normal_decomp fr.det zero]
    exact mw
  exact high.advance hb fr.hp fr.hq (by decide) hc (by decide) hn (by omega)
    gap (by omega) enter out vl

theorem Setting.line_end (u : Setting b p q D d) (fr : Frame p q t s)
    (line : ∀ w, Linked b p q w → dot w t = 0) :
    ∃ n, Linked b p q (times n (normal t)) ∧ TopRate b p q t n 1 := by
  let P := fun i : Int =>
    0 ≤ i ∧ Linked b p q (times i (normal t)) ∧ Attain b p q t i 1
  have zero : P 0 := by
    refine ⟨Int.le_refl _,?_,attain_zero u.stable p q t 1⟩
    rw [times_zero]; exact .start
  have bound (i : Int) (hi : P i) : i ≤ d (lattice p q s) := by
    have le := hi.2.1.under u s
    rwa [dot_left,normal_dot,fr.det,Int.mul_one,Int.one_mul] at le
  obtain ⟨n,⟨hn,link,atn⟩,maximal⟩ := intMax P id 0 zero (d (lattice p q s)) bound
  refine ⟨n,link,EndRate.top ⟨hn,by decide,atn,?_⟩ fr u.per u.grad⟩
  intro pass
  obtain ⟨w,lw,big,att⟩ := pass.higher_integer fr u.stable hn atn link
  have eq := line w lw
  have mem : P (dot w s) := by
    refine ⟨by omega,?_,att eq⟩
    rw [← Point.normal_decomp fr.det eq]
    exact lw
  exact Int.not_le_of_gt big (maximal _ mem)

theorem Setting.segment_linked (u : Setting b p q D d) (thin : ¬ HasArea b p q)
    (nonzero : ∃ v, Linked b p q v ∧ v ≠ O) :
    ∃ f, Point.Segment p q (budgetRadius p q) f ∧
      TopRate b f.p f.q f.t f.hi 1 ∧ TopRate b f.p f.q (Point.neg f.t) (-f.lo) 1 ∧
      (∀ w, Linked b f.p f.q w → dot w f.t = 0) ∧
      ∀ hi, Linked b f.p f.q (Point.segSlope f hi) := by
  obtain ⟨v,lv,nv⟩ := nonzero
  obtain ⟨w,nw,lw,sh⟩ := lv.first nv
  obtain ⟨t,s,a,pos,eq,det,_,short⟩ := Point.primitive_normal nw
  have line (z : Site) (lz : Linked b p q z) : dot z t = 0 := by
    have par : determinant z w = 0 :=
      Classical.byContradiction (fun bad => thin ⟨z,w,lz,lw,bad⟩)
    have rel : determinant z w = a * dot z t := by
      rw [eq]; simp only [determinant,times,normal,dot]; grind
    exact (Int.mul_eq_zero.mp (rel.symm.trans par)).resolve_left (Int.ne_of_gt pos)
  have opp (z : Site) (lz : Linked b p q z) : dot z (Point.neg t) = 0 := by
    have h := line z lz
    simp only [Point.neg,dot,Int.mul_neg] at h ⊢
    omega
  have rev : determinant (Point.neg t) (Point.neg s) = 1 := by
    simpa only [determinant,Point.neg,Int.neg_mul_neg] using det
  obtain ⟨m,lm,top⟩ := u.line_end ⟨u.hp,u.hq,det⟩ line
  obtain ⟨n,ln,bot⟩ := u.line_end ⟨u.hp,u.hq,rev⟩ opp
  rw [eq] at sh
  have big := top.2.2.2 a 1 (by decide) (sh.attain u.hp u.hq pos)
  have low := bot.1
  let f : Point.Face := ⟨p,q,u.hp,u.hq,t,s,det,0,by decide,-n,m,by omega⟩
  have ends (hi : Bool) : Linked b p q (Point.segSlope f hi) := by
    cases hi
    · have lo : Point.segSlope f false = times n (normal (Point.neg t)) := by
        change times (-n) (normal t) = _
        simp [times,normal,Point.neg,Int.neg_mul,Int.mul_neg]
      rw [lo]
      exact ln
    · exact lm
  refine ⟨f,Point.Segment.of_face ⟨rfl,rfl⟩ short rfl (show -n ≤ 0 by omega)
    top.1 (fun hi => (ends hi).radius_bound u),top,?_,line,ends⟩
  change TopRate b p q (Point.neg t) (- -n) 1
  rwa [Int.neg_neg]

theorem Setting.segment (u : Setting b p q D d) (thin : ¬ HasArea b p q)
    (nonzero : ∃ v, Linked b p q v ∧ v ≠ O) :
    ∃ f, Point.Segment p q (budgetRadius p q) f ∧
      TopRate b f.p f.q f.t f.hi 1 ∧ TopRate b f.p f.q (Point.neg f.t) (-f.lo) 1 ∧
      ∀ w, Linked b f.p f.q w → dot w f.t = 0 := by
  obtain ⟨f,seg,top,bot,line,_⟩ := u.segment_linked thin nonzero
  exact ⟨f,seg,top,bot,line⟩

end Arena.Slope
