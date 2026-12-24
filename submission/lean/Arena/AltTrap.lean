import Arena.AltPerturb

/-! A bounded contact propagating in a half-strip is impossible on a
winning start. Conversely, a local bounded witness in each required
class supplies a strict perturbed template. -/
namespace Arena.Alt
open Arena.Slope

variable {p q : Nat} {b : Field} {F L : Signed} {v u : Site} {k : Int}
    {X Y n : Site} {x : Site} {s : Dir → Prop} {B : Nat} {Q : Site → Prop}

def Trap (b : Field) (p q : Nat) (F : Signed) (k : Int) (Q : Site → Prop)
    (X Y : Site) (B : Nat) (x : Site) : Prop :=
  ∃ (y : Site) (P : Site → Prop) (T : Int), repOf p q y = repOf p q x ∧ P y ∧
    ∀ z, P z → HalfStrip B X Y y z →
      projection X z ≤ T ∧ (Q z → ActiveRow b F k z (fun e => P (e.act z)))

theorem Trap.mono {B' : Nat} (h : Trap b p q F k Q X Y B x) (le : B' ≤ B) :
    Trap b p q F k Q X Y B' x := by
  obtain ⟨y,P,t,a,d,r⟩ := h
  exact ⟨y,P,t,a,d,fun z hz hs => r z hz (by unfold HalfStrip at *; omega)⟩

theorem Trap.empty (h : ¬Q x) : Trap b p q F k Q X Y B x :=
  ⟨x,fun z => z = x,projection X x,rfl,rfl,by
    rintro z rfl _
    exact ⟨Int.le_refl _,fun hh => False.elim (h hh)⟩⟩

theorem affine_price (hp : 0 < p) (hq : 0 < q) (a : Site) (v : Cell p q → Int) :
    Affine p q (fullSlope p q a) (fun x => projection a x + v (cell hp hq x)) := by
  intro x i
  have := affine_dot p q a x i
  simp only [cell_move]
  unfold projection
  unfold dot at *
  omega

def emptyRows (p q : Nat) : Rows p q where
  ok _ _ := True
  mono _ _ _ _ _ := trivial
  total _ := trivial

def direct (X Y n : Site) : Site := (n.1*X.1+n.2*Y.1,n.1*X.2+n.2*Y.2)

theorem from_traps (hp : 0 < p) (hq : 0 < q) (X Y : Site) :
    ∃ B, ∀ {b : Field} {F : Signed} {k : Int} {Q : Site → Prop} {v : Site},
      Axial b p q → Affine p q v F → Point.Periodic Q p q →
      (∀ x, Trap b p q F k Q X Y B x) →
      ∃ (n : Site) (L : Signed), 0 < n.1 ∧ Affine p q (fullSlope p q (direct X Y n)) L ∧
        ∀ x, Q x → ActiveRow b F k x (fun e => L (e.act x) ≤ L x) := by
  let base := (emptyRows p q).game hp hq
  obtain ⟨C,hC⟩ := base.step_bound (jump X Y)
  let B := base.halfWidth C
  refine ⟨B,?_⟩
  intro b F k Q v per aff periodic trap
  have qCell (z : Site) : Q (cell hp hq z).val ↔ Q z := by
    have := periodic (cell hp hq z).val (Slope.cell p q z)
    change Q (moveBy p q (Slope.cell p q z) (repOf p q z)) ↔ Q (repOf p q z) at this
    rw [move_rep hp hq] at this
    exact this.symm
  let ok (i : Cell p q) (s : Dir → Prop) := Q i.val → ActiveRow b F k i.val s
  have total (i : Cell p q) : ok i (fun _ => True) := by
    intro qi
    obtain ⟨y,P,t,rep,py,close⟩ := trap i.val
    have ce : cell hp hq y = i :=
      Eq.trans (Subtype.ext rep : cell hp hq y = cell hp hq i.val) (cell_rep hp hq i)
    have qy := (qCell y).mp (by rw [ce]; exact qi)
    have pay := (close y py (by unfold HalfStrip; omega)).2 qy
    have h := active_cell hp hq per aff pay
    rw [ce] at h
    exact h.mono (fun _ _ => trivial)
  let rows : Rows p q := ⟨ok,fun _ _ _ h t qi => (h qi).mono t,total⟩
  let g := rows.game hp hq
  have existsLow : ∃ (n : Site) (price : Cell p q → Int), 0 < n.1 ∧
      g.slow (fun _ => True) (score (jump X Y) n) price := by
    apply Classical.byContradiction
    intro bad
    have no : g.NoTotal (jump X Y) := by
      rintro n hn ⟨pr,h⟩
      exact bad ⟨n,pr,hn,h⟩
    obtain ⟨A,⟨i,hi⟩,_,force⟩ := Game.confined_uniform (rows.planar hp hq X Y) no hC
    obtain ⟨y,P,t,rep,py,close⟩ := trap i.val
    have ce : cell hp hq y = i :=
      Eq.trans (Subtype.ext rep : cell hp hq y = cell hp hq i.val) (cell_rep hp hq i)
    have win := force _ (ce.symm ▸ hi : A (cell hp hq y))
    have step (z : Site) (pz : P z) (hs : HalfStrip B X Y y z) :
        rows.ok (cell hp hq z) (fun e => P (e.act z)) := by
      intro qz
      exact active_cell hp hq per aff ((close z pz hs).2 ((qCell z).mp qz))
    obtain ⟨z,pz,hs,far⟩ := confined_of_delta win py step (t-projection X y+1)
    have := (close z pz hs).1
    omega
  obtain ⟨n,price,hn,off⟩ := existsLow
  let a := direct X Y n
  let L (x : Site) := projection a x + price (cell hp hq x)
  refine ⟨n,L,hn,?_,?_⟩
  · exact affine_price hp hq a price
  intro x qx
  let i := cell hp hq x
  let j := Slope.cell p q x
  have eq : moveBy p q j i.val = x := move_rep hp hq x
  have h := off i trivial
  change ok i _ at h
  obtain ⟨h,hh,fit,mask⟩ := h ((qCell x).mpr qx)
  let H : Signed := fun z => h (moveBy p q (-j.1,-j.2) z)
  have hc (z : Site) : H (moveBy p q j z) = h z := by
    unfold H
    rw [← move_sum,show shift j (-j.1,-j.2) = O by apply Prod.ext <;> simp only [shift,O] <;> omega,
      move_zero]
  have lift (e : Dir) : H (e.act x) = h (e.act i.val) := by
    conv => lhs; rw [← eq,Dir.move,hc]
  have ctr : H x = h i.val := by conv => lhs; rw [← eq,hc]
  have shiftF (e : Dir) : F (e.act x)-F x = F (e.act i.val)-F i.val := by
    conv => lhs; rw [← eq,Dir.move,aff _ j,aff _ j]
    omega
  refine ⟨H,?_,?_,?_⟩
  · obtain ⟨e,w,r,s⟩ := move_succ p q j i.val
    have eqb : b (moveBy p q j i.val) = b i.val := per _ j.1 j.2
    rw [At,← eq,eqb,e,w,r,s,hc,hc,hc,hc,hc]
    exact hh
  · intro y edge
    obtain ⟨e,rfl⟩ := adj_act edge
    rw [lift,ctr,shiftF]
    exact fit _ (e.adj i.val)
  intro e tight
  rw [lift,ctr,shiftF] at tight
  have he := (mask e tight).2
  change score (jump X Y) n i e + price (cell hp hq (e.act i.val)) ≤ price i at he
  unfold i at he
  rw [cell_next] at he
  have proj : projection a (e.act x) = projection a x + score (jump X Y) n i e := by
    rw [Dir.act,projection_shift]
    apply congrArg (projection a x + ·)
    simp only [a,direct,score,projection,jump]
    grind
  unfold L
  rw [proj]
  unfold i
  omega

end Arena.Alt
